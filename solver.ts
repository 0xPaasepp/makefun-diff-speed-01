// solver.ts — WASM exact Myers diff (makefun-diff 1.0.0 compatible), AssemblyScript.
// v4: NO interning pass. Each line is a 64-bit content hash (full-line,
// splitmix-finalized, top bit clear so sentinels can never collide) plus a
// (start, len) record into the original text — the search compares hashes,
// the patch reads text straight from the records. Anchor uniqueness comes
// from a hash->count table (counts only, no memcmp: a merged count can only
// drop an anchor, never create a false one — a false anchor would need 16
// consecutive 63-bit hash collisions). The patch is written as JSON-escaped
// bytes straight into the answers buffer (no UTF-16 patch buffer, no
// separate escape pass) on the batch path; solveOne keeps a UTF-16 emitter
// for the run(input) contract.
// Everything is UTF-16 code units throughout. No GC, no imports but
// env.abort, no I/O.

const KEEP: i32 = 0;
const DEL: i32 = 1;
const INS: i32 = 2;
const ANCHOR_MIN: i32 = 50;
const ANCHOR_W: i32 = 16;
const CONTEXT: i32 = 3;

// ---------- allocator ----------
// One bump allocator, two regions: a fixed 64 MiB perm region (input JSON,
// answers buffer, solveOne patch buffer — all must survive a per-case tmp
// reset) and a tmp region above it that grows with the memory and is reset
// per case / per solveOne call.
const PERM_SIZE: usize = 64 * 1024 * 1024;
let permPtr: usize = 0;
let permEnd: usize = 0;
let tmpPtr: usize = 0;
let tmpEnd: usize = 0;
let tmpBase: usize = 0;
let inited: bool = false;

function ensureInit(): void {
  if (inited) return;
  inited = true;
  const base: usize = <usize>memory.size() << 16;
  permPtr = base;
  permEnd = base + PERM_SIZE;
  tmpPtr = permEnd;
  tmpEnd = tmpPtr;
  // Grow the memory so the perm region exists (lazy commit, cheap).
  const needPages: i32 = <i32>((permEnd - base + 65535) >> 16);
  if (needPages > 0) {
    if (memory.grow(needPages) < 0) unreachable();
    tmpEnd = permEnd;
  }
  tmpBase = permEnd;
  gScratch = permAlloc(256);
}

function permAlloc(n: usize): usize {
  n = (n + 7) & ~(<usize>7);
  if (permPtr + n > permEnd) unreachable(); // perm region is 64 MiB; sized for this bounty
  const p = permPtr;
  permPtr += n;
  return p;
}

let gGrowCount: i32 = 0;
export function getGrowCount(): i32 { return gGrowCount; }
function tmpAlloc(n: usize): usize {
  n = (n + 7) & ~(<usize>7);
  if (tmpPtr + n > tmpEnd) {
    // GROW BATCHING (v6 experiment): grow by at least 1024 pages (64 MiB)
    // so the tmp region grows in a handful of big steps instead of one
    // exact-size grow per allocation. Each memory.grow can trigger a GC
    // finalization; batching them should cut GC time on the cold run.
    // Untouched pages cost nothing (lazy commit).
    const need = tmpPtr + n - tmpEnd;
    let pages: i32 = <i32>((need + 65535) >> 16);
    if (pages < 1024) pages = 1024;
    if (memory.grow(pages) < 0) unreachable();
    gGrowCount++;
    tmpEnd += <usize>pages << 16;
  }
  const p = tmpPtr;
  tmpPtr += n;
  return p;
}

function tmpMark(): usize { return tmpPtr; }
function tmpReset(m: usize): void { tmpPtr = m; }

// ---------- small helpers ----------
function nextPow2(n: i32): i32 {
  let p: i32 = 1024;
  while (p < n) p <<= 1;
  return p;
}

// Write an ASCII string literal as u16 units; returns the new cursor.
function writeStr(out: usize, s: string): usize {
  for (let i: i32 = 0; i < s.length; i++) {
    store<u16>(out, s.charCodeAt(i));
    out += 2;
  }
  return out;
}

// Write a non-negative decimal into out (u16 units), return units written.
let gScratch: usize = 0;
function writeU32(out: usize, v: i32): i32 {
  let x: i32 = v;
  if (x == 0) {
    store<u16>(out, 48);
    return 1;
  }
  let digits: i32 = 0;
  while (x > 0) {
    store<u8>(gScratch + digits, 48 + (x % 10));
    x = <i32>(x / 10);
    digits++;
  }
  for (let i: i32 = 0; i < digits; i++) store<u16>(out + (i << 1), load<u8>(gScratch + digits - 1 - i));
  return digits;
}

// ---------- lines: records + 64-bit hashes, no interning ----------
// Two arrays per text, kept separate so the search reads contiguous u64
// hashes (stride 8) and the patch reads contiguous (start, len) pairs:
// the hash is over the line's full units (length mixed in,
// splitmix-finalized); forced odd and top-bit-clear, so 0 never occurs
// (empty table slot) and the Myers sentinels (all top bits set) can never
// equal a real hash. (An earlier interleaved 16-byte record layout made
// every hot loop do strided loads and cost back everything interning had
// saved.)
let gA: usize = 0;      // u64 line hashes of the old text (contiguous)
let gB: usize = 0;      // u64 line hashes of the new text (contiguous)
let gRecA: usize = 0;   // (start, len) i32 pairs of the old text's lines
let gRecB: usize = 0;   // (start, len) i32 pairs of the new text's lines
let gN: i32 = 0;
let gM: i32 = 0;
// hash -> (count in A, count in B) table, for anchor uniqueness.
let gCntHash: usize = 0;
let gCntA: usize = 0;
let gCntB: usize = 0;
let gCntMask: i32 = 0;
let gSlotA: usize = 0;  // i32 table slot per line of A
let gSlotB: usize = 0;  // i32 table slot per line of B
let gUniqA: usize = 0;  // u8 per line of A: its hash occurs once in each text
let gUniqB: usize = 0;  // u8 per line of B
// runs buffer: pairs (kind, count) as i32s
let gRuns: usize = 0;
let gRunsLen: i32 = 0;  // number of pairs
let gRunsCap: i32 = 0;
let gOutLen: i32 = 0;   // patch length (units) of the last diffCore (UTF-16 path)

function runsReset(): void {
  // The runs buffer lives in the tmp arena, which the caller resets between
  // calls — so the buffer itself must be dropped here, not just its length,
  // or the next call would write runs into memory re-allocated for the records.
  gRuns = 0;
  gRunsCap = 0;
  gRunsLen = 0;
}
function runsPush(kind: i32, count: i32): void {
  if (count == 0) return;
  if (gRunsLen > 0) {
    const lastKind = load<i32>(gRuns + ((gRunsLen - 1) << 3));
    if (lastKind == kind) {
      const p = gRuns + ((gRunsLen - 1) << 3) + 4;
      store<i32>(p, load<i32>(p) + count);
      return;
    }
  }
  if (gRunsLen == gRunsCap) {
    const ncap = gRunsCap == 0 ? 1024 : gRunsCap * 2;
    const np = tmpAlloc(<usize>ncap << 3);
    if (gRunsLen > 0) memory.copy(np, gRuns, <usize>gRunsLen << 3);
    gRuns = np;
    gRunsCap = ncap;
  }
  store<i32>(gRuns + (gRunsLen << 3), kind);
  store<i32>(gRuns + (gRunsLen << 3) + 4, count);
  gRunsLen++;
}

// The 64-bit hash of a line (textPtr + start*2, len units): the length
// mixed in, then one xor-multiply per 8 units (u64 chunk), the tail folded
// unit by unit, splitmix-finalized. A collision needs a true 63-bit
// collision on non-adversarial generated lines.
@inline
function hashLine(textPtr: usize, start: i32, len: i32): u64 {
  let h: u64 = <u64><u32>len * <u64>0x9E3779B97F4A7C15;
  let i: i32 = 0;
  const end8 = len & ~7;
  // A u64 load is 4 units; fold a whole 16-byte chunk (8 units, two u64
  // lanes) per step so every unit is hashed. (A single u64 load with i += 8
  // silently skipped units 4-7, 12-15, ... — lines differing only there
  // collided, e.g. 'line 199' vs 'line 100'.)
  while (i < end8) {
    const v = v128.load(textPtr + ((start + i) << 1));
    h = (h ^ <u64>i64x2.extract_lane(v, 0)) * <u64>0x100000001B3;
    h = (h ^ <u64>i64x2.extract_lane(v, 1)) * <u64>0x100000001B3;
    i += 8;
  }
  while (i < len) {
    h = (h ^ <u64>load<u16>(textPtr + ((start + i) << 1))) * <u64>0x100000001B3;
    i++;
  }
  h ^= h >> 30; h *= <u64>0xBF58476D1CE4E5B9; h ^= h >> 27; h *= <u64>0x94D049BB133111EB; h ^= h >> 31;
  return (h & <u64>0x7FFFFFFFFFFFFFFE) | 1;
}

// The two arrays tokenize() is filling (growing, doubling together).
let gTokHash: usize = 0;
let gTokRec: usize = 0;
let gTokCap: i32 = 0;
let gTokLen: i32 = 0;
@inline
function tokPush(start: i32, len: i32, hash: u64): void {
  if (gTokLen == gTokCap) {
    const ncap = gTokCap == 0 ? 1024 : gTokCap * 2;
    const nh = tmpAlloc(<usize>ncap << 3);
    const nr = tmpAlloc(<usize>ncap << 3);
    if (gTokLen > 0) {
      memory.copy(nh, gTokHash, <usize>gTokLen << 3);
      memory.copy(nr, gTokRec, <usize>gTokLen << 3);
    }
    gTokHash = nh; gTokRec = nr; gTokCap = ncap;
  }
  store<u64>(gTokHash + (<usize>gTokLen << 3), hash);
  const r = gTokRec + (<usize>gTokLen << 3);
  store<i32>(r, start);
  store<i32>(r + 4, len);
  gTokLen++;
}

// Tokenize a text into hashes + (start, len) pairs (one per line);
// returns the line count and leaves the array pointers in gTokHash /
// gTokRec. A line ends at each \n; a tail without \n is a line. The hash
// of each line is computed in the same pass over its units (they are hot
// in cache from the \n scan).
// One pass over the text: the SIMD \n scan and the hash fold run together.
// Chunks restart at each line start, so the 8-unit groups are line-relative
// (identical lines hash identically wherever they sit). A line's units are
// folded as complete 8-unit groups (two u64 lanes, one multiply each) plus
// the tail (at most 8 units, one multiply each, the trailing \n included);
// the length is mixed in at the end, then splitmix-finalized, forced odd
// and top-bit-clear, exactly as hashLine did — this replaces hashLine, which
// re-read the whole text a second time. The line length INCLUDES its \n.
function tokenize(textPtr: usize, len: i32): i32 {
  gTokLen = 0;
  gTokCap = 0;
  gTokHash = 0;
  gTokRec = 0;
  let start: i32 = 0;   // start of the current line
  let i: i32 = 0;       // scan position; always a line-relative multiple of 8, or == start
  let h: u64 = <u64>0xCBF29CE484222325;
  const splatNL = i16x8.splat(10);
  while (i + 8 <= len) {
    const chunk = v128.load(textPtr + (i << 1));
    const m = i16x8.bitmask(i16x8.eq(chunk, splatNL));
    if (m == 0) {
      h = (h ^ <u64>i64x2.extract_lane(chunk, 0)) * <u64>0x100000001B3;
      h = (h ^ <u64>i64x2.extract_lane(chunk, 1)) * <u64>0x100000001B3;
      i += 8;
      continue;
    }
    const k = ctz(m); // first \n lane (0..7); the line ends at i + k
    for (let t: i32 = 0; t <= k; t++) h = (h ^ <u64>load<u16>(textPtr + ((i + t) << 1))) * <u64>0x100000001B3;
    const lineLen = i + k + 1 - start;
    tokPush(start, lineLen, finishHash(h, lineLen));
    i = i + k + 1;
    start = i;
    h = <u64>0xCBF29CE484222325;
  }
  while (i < len) {
    const u = load<u16>(textPtr + (i << 1));
    h = (h ^ <u64>u) * <u64>0x100000001B3;
    if (u == 10) {
      const lineLen = i + 1 - start;
      tokPush(start, lineLen, finishHash(h, lineLen));
      start = i + 1;
      h = <u64>0xCBF29CE484222325;
    }
    i++;
  }
  if (start < len) {
    const lineLen = len - start;
    tokPush(start, lineLen, finishHash(h, lineLen));
  }
  return gTokLen;
}
@inline
function finishHash(h: u64, lineLen: i32): u64 {
  h ^= <u64><u32>lineLen * <u64>0x9E3779B97F4A7C15;
  h ^= h >> 30; h *= <u64>0xBF58476D1CE4E5B9; h ^= h >> 27; h *= <u64>0x94D049BB133111EB; h ^= h >> 31;
  return (h & <u64>0x7FFFFFFFFFFFFFFE) | 1;
}

// Build the hash->count table over both texts' lines, and the per-line
// uniqueness bytes (a line is unique when its hash occurs exactly once in
// each text). A merged count (two different lines, one hash) can only make
// a truly-unique line look shared, which drops an anchor — never a wrong
// script, since anchors are only an optimization over Myers.
function cntBuild(): void {
  const cap = nextPow2((gN + gM) * 2);
  gCntHash = tmpAlloc(<usize>cap << 3);
  gCntA = tmpAlloc(<usize>cap << 2);
  gCntB = tmpAlloc(<usize>cap << 2);
  memory.fill(gCntHash, 0, <usize>cap << 3);
  memory.fill(gCntA, 0, <usize>cap << 2);
  memory.fill(gCntB, 0, <usize>cap << 2);
  gCntMask = cap - 1;
  gSlotA = tmpAlloc(<usize>gN << 2);
  gSlotB = tmpAlloc(<usize>gM << 2);
  for (let i: i32 = 0; i < gN; i++) {
    const h = load<u64>(gA + (i << 3));
    let idx = <i32>(h & <u64>gCntMask);
    while (true) {
      const sh = load<u64>(gCntHash + (idx << 3));
      if (sh == 0) {
        store<u64>(gCntHash + (idx << 3), h);
        store<i32>(gCntA + (idx << 2), 1);
        store<i32>(gSlotA + (i << 2), idx);
        break;
      }
      if (sh == h) {
        const p = gCntA + (idx << 2);
        store<i32>(p, load<i32>(p) + 1);
        store<i32>(gSlotA + (i << 2), idx);
        break;
      }
      idx = (idx + 1) & gCntMask;
    }
  }
  for (let j: i32 = 0; j < gM; j++) {
    const h = load<u64>(gB + (j << 3));
    let idx = <i32>(h & <u64>gCntMask);
    while (true) {
      const sh = load<u64>(gCntHash + (idx << 3));
      if (sh == 0) {
        store<u64>(gCntHash + (idx << 3), h);
        store<i32>(gCntB + (idx << 2), 1);
        store<i32>(gSlotB + (j << 2), idx);
        break;
      }
      if (sh == h) {
        const p = gCntB + (idx << 2);
        store<i32>(p, load<i32>(p) + 1);
        store<i32>(gSlotB + (j << 2), idx);
        break;
      }
      idx = (idx + 1) & gCntMask;
    }
  }
  gUniqA = tmpAlloc(<usize>gN);
  gUniqB = tmpAlloc(<usize>gM);
  for (let i: i32 = 0; i < gN; i++) {
    const s = load<i32>(gSlotA + (i << 2));
    store<u8>(gUniqA + i, (load<i32>(gCntA + (s << 2)) == 1 && load<i32>(gCntB + (s << 2)) == 1) ? 1 : 0);
  }
  for (let j: i32 = 0; j < gM; j++) {
    const s = load<i32>(gSlotB + (j << 2));
    store<u8>(gUniqB + j, (load<i32>(gCntA + (s << 2)) == 1 && load<i32>(gCntB + (s << 2)) == 1) ? 1 : 0);
  }
}

// ---------- anchors ----------
// Rolling window hashes over line ids (W consecutive lines), as in v2.
// The window hash folds the LOW 32 bits of each line hash; a window match
// is always verified against the full 64-bit hashes, so a folded collision
// only costs a probe.
function windowHashes(recs: usize, off: i32, len: i32, W: i32, P: i32, pow: i32): usize {
  const count = len - W + 1;
  if (count <= 0) return 0;
  const arr = tmpAlloc(<usize>count << 2);
  let h: i32 = 0;
  for (let t: i32 = 0; t < W; t++) h = h * P + <i32>load<u32>(recs + ((off + t) << 3));
  store<i32>(arr, h);
  for (let i: i32 = 1; i < count; i++) {
    h = (h - <i32>load<u32>(recs + ((off + i - 1) << 3)) * pow) * P + <i32>load<u32>(recs + ((off + i + W - 1) << 3));
    store<i32>(arr + (i << 2), h);
  }
  return arr;
}

// A window hash table: (hash u32, firstPos i32, count i32) per slot.
let gWinHash: usize = 0;
let gWinPos: usize = 0;
let gWinCnt: usize = 0;
let gWinMask: i32 = 0;
function winTabBuild(arrH: usize, count: i32): void {
  const cap = nextPow2(count * 2);
  gWinHash = tmpAlloc(<usize>cap << 2);
  gWinPos = tmpAlloc(<usize>cap << 2);
  gWinCnt = tmpAlloc(<usize>cap << 2);
  memory.fill(gWinCnt, 0, <usize>cap << 2);
  gWinMask = cap - 1;
  for (let i: i32 = 0; i < count; i++) {
    const h = load<u32>(arrH + (i << 2));
    let idx = <i32>(h & <u32>gWinMask);
    while (true) {
      if (load<i32>(gWinCnt + (idx << 2)) == 0) {
        store<u32>(gWinHash + (idx << 2), h);
        store<i32>(gWinPos + (idx << 2), i);
        store<i32>(gWinCnt + (idx << 2), 1);
        break;
      }
      if (load<u32>(gWinHash + (idx << 2)) == h) {
        const p = gWinCnt + (idx << 2);
        store<i32>(p, load<i32>(p) + 1);
        break;
      }
      idx = (idx + 1) & gWinMask;
    }
  }
}

// Anchor runs, as (i, j, len) triples; count in gAnchorLen.
let gAnchors: usize = 0;
let gAnchorLen: i32 = 0;

// A line at (offA + i0) in A is "unique" when its hash occurs exactly once
// in each text (precomputed byte in gUniqA).
@inline
function uniqAtLine(offA: i32, i0: i32): bool {
  return load<u8>(gUniqA + offA + i0) != 0;
}

function findAnchors(offA: i32, offB: i32, n: i32, m: i32, minLen: i32): void {
  const W = ANCHOR_W;
  gAnchorLen = 0;
  if (n < W || m < W || minLen < W) return;
  const P: i32 = 1315423911;
  let pow: i32 = 1;
  for (let t: i32 = 0; t < W - 1; t++) pow = pow * P;
  const hA = windowHashes(gA, offA, n, W, P, pow);
  const hB = windowHashes(gB, offB, m, W, P, pow);
  // Build B's table, keep a copy of its base pointers (winTabBuild overwrites the globals).
  winTabBuild(hB, m - W + 1);
  const bHash = gWinHash, bPos = gWinPos, bCnt = gWinCnt, bMask = gWinMask;
  winTabBuild(hA, n - W + 1);
  const aHash = gWinHash, aPos = gWinPos, aCnt = gWinCnt, aMask = gWinMask;

  // Temporary run list (triples), grown as needed.
  let runsCap: i32 = 64;
  let runs = tmpAlloc(<usize>runsCap * 12);
  let runsLen: i32 = 0;
  let coveredEnd: i32 = -1;
  for (let i: i32 = 0; i + W <= n; i++) {
    if (i < coveredEnd) continue;
    const h = load<u32>(hA + (i << 2));
    // A side: count must be exactly 1.
    let idx = <i32>(h & <u32>aMask);
    let aPosFound: i32 = -1, aCntFound: i32 = 0;
    while (true) {
      const c = load<i32>(aCnt + (idx << 2));
      if (c == 0) break;
      if (load<u32>(aHash + (idx << 2)) == h) { aPosFound = load<i32>(aPos + (idx << 2)); aCntFound = c; break; }
      idx = (idx + 1) & aMask;
    }
    if (aCntFound != 1) continue;
    idx = <i32>(h & <u32>bMask);
    let bPosFound: i32 = -1, bCntFound: i32 = 0;
    while (true) {
      const c = load<i32>(bCnt + (idx << 2));
      if (c == 0) break;
      if (load<u32>(bHash + (idx << 2)) == h) { bPosFound = load<i32>(bPos + (idx << 2)); bCntFound = c; break; }
      idx = (idx + 1) & bMask;
    }
    if (bCntFound != 1) continue;
    const j = bPosFound;
    let ok: bool = true;
    for (let t: i32 = 0; t < W; t++) {
      if (load<u64>(gA + ((offA + i + t) << 3)) != load<u64>(gB + ((offB + j + t) << 3))) { ok = false; break; }
    }
    if (!ok) continue;
    let i0 = i, j0 = j, len = W;
    while (i0 > 0 && j0 > 0 && load<u64>(gA + ((offA + i0 - 1) << 3)) == load<u64>(gB + ((offB + j0 - 1) << 3))) { i0--; j0--; len++; }
    while (i0 + len < n && j0 + len < m && load<u64>(gA + ((offA + i0 + len) << 3)) == load<u64>(gB + ((offB + j0 + len) << 3))) len++;
    while (len > 0 && !uniqAtLine(offA, i0)) { i0++; j0++; len--; }
    while (len > 0 && !uniqAtLine(offA, i0 + len - 1)) len--;
    if (len < minLen) continue;
    let uniq: i32 = 0;
    for (let t: i32 = 0; t < len; t++) {
      if (load<u8>(gUniqA + offA + i0 + t) != 0) uniq++;
    }
    if (uniq * 2 < len) continue;
    if (runsLen == runsCap) {
      const ncap = runsCap * 2;
      const np = tmpAlloc(<usize>ncap * 12);
      memory.copy(np, runs, <usize>runsLen * 12);
      runs = np;
      runsCap = ncap;
    }
    store<i32>(runs + (runsLen * 12), i0);
    store<i32>(runs + (runsLen * 12) + 4, j0);
    store<i32>(runs + (runsLen * 12) + 8, len);
    runsLen++;
    if (i0 + len > coveredEnd) coveredEnd = i0 + len;
  }
  // Longest first (insertion sort; runs are few), then keep non-overlapping,
  // non-crossing runs, then sort the kept by i.
  for (let i: i32 = 1; i < runsLen; i++) {
    const ti = load<i32>(runs + (i * 12)), tj = load<i32>(runs + (i * 12) + 4), tl = load<i32>(runs + (i * 12) + 8);
    let k: i32 = i - 1;
    while (k >= 0) {
      const kl = load<i32>(runs + (k * 12) + 8);
      const ki = load<i32>(runs + (k * 12));
      if (kl > tl || (kl == tl && ki < ti)) break;
      memory.copy(runs + ((k + 1) * 12), runs + (k * 12), 12);
      k--;
    }
    store<i32>(runs + ((k + 1) * 12), ti);
    store<i32>(runs + ((k + 1) * 12) + 4, tj);
    store<i32>(runs + ((k + 1) * 12) + 8, tl);
  }
  const kept = tmpAlloc(<usize>runsLen * 12);
  let keptLen: i32 = 0;
  for (let r: i32 = 0; r < runsLen; r++) {
    const ri = load<i32>(runs + (r * 12)), rj = load<i32>(runs + (r * 12) + 4), rl = load<i32>(runs + (r * 12) + 8);
    let clash: bool = false;
    for (let k: i32 = 0; k < keptLen; k++) {
      const ki = load<i32>(kept + (k * 12)), kj = load<i32>(kept + (k * 12) + 4), kl = load<i32>(kept + (k * 12) + 8);
      if (ri < ki + kl && ki < ri + rl) { clash = true; break; }
      if (rj < kj + kl && kj < rj + rl) { clash = true; break; }
      if ((ri < ki) != (rj < kj)) { clash = true; break; }
    }
    if (!clash) {
      store<i32>(kept + (keptLen * 12), ri);
      store<i32>(kept + (keptLen * 12) + 4, rj);
      store<i32>(kept + (keptLen * 12) + 8, rl);
      keptLen++;
    }
  }
  // Sort kept by i (insertion sort).
  for (let i: i32 = 1; i < keptLen; i++) {
    const ti = load<i32>(kept + (i * 12)), tj = load<i32>(kept + (i * 12) + 4), tl = load<i32>(kept + (i * 12) + 8);
    let k: i32 = i - 1;
    while (k >= 0 && load<i32>(kept + (k * 12)) > ti) {
      memory.copy(kept + ((k + 1) * 12), kept + (k * 12), 12);
      k--;
    }
    store<i32>(kept + ((k + 1) * 12), ti);
    store<i32>(kept + ((k + 1) * 12) + 4, tj);
    store<i32>(kept + ((k + 1) * 12) + 8, tl);
  }
  gAnchors = kept;
  gAnchorLen = keptLen;
}

// ---------- Myers ----------
// The snake from (x, y) along a diagonal: follow equal hashes as far as
// they go. Returns the new x (y advances by the same amount). SIMD compares
// 2 hashes at a time while at least 2 remain in both arrays. The sentinels
// past each array's end (top bits set) can never equal a real hash, so the
// SIMD path needs no bounds check beyond the loop condition.
const SENT_A: u64 = <u64>0xFFFFFFFFFFFFFFFD;
const SENT_B: u64 = <u64>0xFFFFFFFFFFFFFFFC;
function snake(Am: usize, Bm: usize, x: i32, y: i32, n: i32, m: i32): i32 {
  while (x + 4 <= n && y + 4 <= m) {
    const m0 = i64x2.bitmask(i64x2.eq(v128.load(Am + (x << 3)), v128.load(Bm + (y << 3))));
    if (m0 != 0x3) return x + ctz(~m0); // first differing lane (0..1)
    const m1 = i64x2.bitmask(i64x2.eq(v128.load(Am + ((x + 2) << 3)), v128.load(Bm + ((y + 2) << 3))));
    if (m1 != 0x3) return x + 2 + ctz(~m1);
    x += 4; y += 4;
  }
  while (x + 2 <= n && y + 2 <= m) {
    const mask = i64x2.bitmask(i64x2.eq(v128.load(Am + (x << 3)), v128.load(Bm + (y << 3))));
    if (mask == 0x3) { x += 2; y += 2; continue; }
    return x + ctz(~mask); // first differing lane (0..1)
  }
  while (x < n && y < m && load<u64>(Am + (x << 3)) == load<u64>(Bm + (y << 3))) { x++; y++; }
  return x;
}

// The runs of the edit script of the middle slices A[offA..offA+n) into
// B[offB..offB+m), appended to gRuns. Port of v2's myersRuns: textbook
// 0-based Myers over sentinel-padded copies, deletion winning ties.
function myersRuns(offA: i32, offB: i32, n: i32, m: i32): void {
  const Am = tmpAlloc(<usize>(n + 1) << 3);
  memory.copy(Am, gA + (offA << 3), <usize>n << 3);
  store<u64>(Am + (n << 3), SENT_A);
  const Bm = tmpAlloc(<usize>(m + 1) << 3);
  memory.copy(Bm, gB + (offB << 3), <usize>m << 3);
  store<u64>(Bm + (m << 3), SENT_B);
  const km = n - m;
  const rowsPtr = tmpAlloc(<usize>(n + m + 1) << 2);
  // d = 0
  let x = snake(Am, Bm, 0, 0, n, m);
  let y = x;
  let cur = tmpAlloc(4);
  store<i32>(cur, x);
  store<usize>(rowsPtr, cur);
  let D: i32 = 0;
  let kf: i32 = 0;
  let done: bool = (x == n && y == m);
  for (let d: i32 = 1; !done && d <= n + m; d++) {
    const prev = load<usize>(rowsPtr + ((d - 1) << 2));
    cur = tmpAlloc(<usize>(2 * d + 1) << 2);
    // k = -d
    {
      let xx = load<i32>(prev);
      let yy = xx + d;
      xx = snake(Am, Bm, xx, yy, n, m);
      store<i32>(cur, xx);
      if (-d == km && xx == n) { D = d; kf = -d; done = true; }
    }
    if (!done) {
      for (let k: i32 = -d + 2, j: i32 = 2; k <= d - 2; k += 2, j += 2) {
        const a = load<i32>(prev + ((j - 2) << 2)) + 1;
        const b = load<i32>(prev + (j << 2));
        let xx = a >= b ? a : b;
        const yy = xx - k;
        xx = snake(Am, Bm, xx, yy, n, m);
        store<i32>(cur + (j << 2), xx);
        if (k == km && xx == n) { D = d; kf = k; done = true; break; }
      }
    }
    if (!done) {
      let xx = load<i32>(prev + ((2 * d - 2) << 2)) + 1;
      const yy = xx - d;
      xx = snake(Am, Bm, xx, yy, n, m);
      store<i32>(cur + ((2 * d) << 2), xx);
      if (d == km && xx == n) { D = d; kf = d; done = true; }
    }
    store<usize>(rowsPtr + (d << 2), cur);
  }
  if (!done) unreachable(); // the search always reaches both ends

  // Walk back from (D, kf), re-deciding each step's move from the same values.
  const kinds = tmpAlloc(<usize>(2 * D + 2) << 2);
  const counts = tmpAlloc(<usize>(2 * D + 2) << 2);
  let kc: i32 = 0;
  let k = kf;
  x = load<i32>(load<usize>(rowsPtr + (D << 2)) + ((k + D) << 2));
  for (let d: i32 = D; d >= 1; d--) {
    const prev = load<usize>(rowsPtr + ((d - 1) << 2));
    const prevLen = 2 * d - 1; // row d-1 holds 2(d-1)+1 entries
    const iR = k + d - 2;
    const iA = k + d;
    let byDel: i32 = -1;
    let byIns: i32 = -1;
    if (iR >= 0 && iR < prevLen) byDel = load<i32>(prev + (iR << 2)) + 1;
    if (iA >= 0 && iA < prevLen) byIns = load<i32>(prev + (iA << 2));
    const isDel = byDel >= byIns;
    const x0 = isDel ? byDel : byIns;
    const sn = x - x0;
    if (sn > 0) {
      store<i32>(kinds + (kc << 2), KEEP);
      store<i32>(counts + (kc << 2), sn);
      kc++;
    }
    store<i32>(kinds + (kc << 2), isDel ? DEL : INS);
    store<i32>(counts + (kc << 2), 1);
    kc++;
    const kPrev = isDel ? k - 1 : k + 1;
    x = load<i32>(prev + ((kPrev + d - 1) << 2));
    k = kPrev;
  }
  if (x > 0) {
    store<i32>(kinds + (kc << 2), KEEP);
    store<i32>(counts + (kc << 2), x);
    kc++;
  }
  for (let i: i32 = kc - 1; i >= 0; i--) runsPush(load<i32>(kinds + (i << 2)), load<i32>(counts + (i << 2)));
}

// The runs of the edit script of the middle slices, split at the anchors.
function anchoredRuns(offA: i32, offB: i32, n: i32, m: i32, minLen: i32): void {
  findAnchors(offA, offB, n, m, minLen);
  if (gAnchorLen == 0) { myersRuns(offA, offB, n, m); return; }
  let ai = offA, bj = offB;
  for (let a: i32 = 0; a < gAnchorLen; a++) {
    const ai0 = load<i32>(gAnchors + (a * 12));
    const aj0 = load<i32>(gAnchors + (a * 12) + 4);
    const alen = load<i32>(gAnchors + (a * 12) + 8);
    const ei = offA + ai0, ej = offB + aj0;
    const cn = ei - ai, cm = ej - bj;
    if (cn != 0 || cm != 0) {
      if (cn == 0) runsPush(INS, cm);
      else if (cm == 0) runsPush(DEL, cn);
      else myersRuns(ai, bj, cn, cm);
    }
    runsPush(KEEP, alen);
    ai = ei + alen;
    bj = ej + alen;
  }
  const cn = offA + n - ai, cm = offB + m - bj;
  if (cn != 0 || cm != 0) {
    if (cn == 0) runsPush(INS, cm);
    else if (cm == 0) runsPush(DEL, cn);
    else myersRuns(ai, bj, cn, cm);
  }
}

// ---------- answers.json ----------
// The answers buffer (perm region), grown by realloc-copy.
let gAnsPtr: usize = 0;
let gAnsLen: i32 = 0;
let gAnsCap: i32 = 0;
function ansReserve(extra: i32): usize {
  if (gAnsLen + extra > gAnsCap) {
    const ncap = (gAnsLen + extra) * 2 + 1024;
    const np = permAlloc(ncap);
    if (gAnsLen > 0) memory.copy(np, gAnsPtr, <usize>gAnsLen);
    gAnsPtr = np;
    gAnsCap = ncap;
  }
  return gAnsPtr + <usize>gAnsLen;
}
function ansPutByte(b: i32): void {
  const p = ansReserve(1);
  store<u8>(p, b);
  gAnsLen += 1;
}
function ansAppend(ptr: usize, len: i32): void {
  if (len == 0) return;
  const p = ansReserve(len);
  memory.copy(p, ptr, <usize>len);
  gAnsLen += len;
}
function ansPutStr(s: string): void {
  for (let i: i32 = 0; i < s.length; i++) ansPutByte(s.charCodeAt(i));
}
function ansPutU32(v: i32): void {
  let x: i32 = v;
  if (x == 0) { ansPutByte(48); return; }
  let digits: i32 = 0;
  while (x > 0) {
    store<u8>(gScratch + digits, 48 + (x % 10));
    x = <i32>(x / 10);
    digits++;
  }
  for (let i: i32 = digits - 1; i >= 0; i--) ansPutByte(load<u8>(gScratch + i));
}

function hexDigit(v: i32): i32 {
  return v < 10 ? 48 + v : 87 + v;
}

// Escape one UTF-16 unit as JSON (single unit; surrogate pairs are handled
// by the caller). Returns the new dst.
function escapeUnit(p: usize, dst: usize): usize {
  const u = load<u16>(p);
  if (u == 34) { store<u8>(dst, 92); store<u8>(dst + 1, 34); return dst + 2; }
  if (u == 92) { store<u8>(dst, 92); store<u8>(dst + 1, 92); return dst + 2; }
  if (u == 10) { store<u8>(dst, 92); store<u8>(dst + 1, 110); return dst + 2; }
  if (u == 13) { store<u8>(dst, 92); store<u8>(dst + 1, 114); return dst + 2; }
  if (u == 9) { store<u8>(dst, 92); store<u8>(dst + 1, 116); return dst + 2; }
  if (u == 8) { store<u8>(dst, 92); store<u8>(dst + 1, 98); return dst + 2; }
  if (u == 12) { store<u8>(dst, 92); store<u8>(dst + 1, 102); return dst + 2; }
  if (u < 0x20) {
    store<u8>(dst, 92); store<u8>(dst + 1, 117); store<u8>(dst + 2, 48); store<u8>(dst + 3, 48);
    store<u8>(dst + 4, hexDigit(u >> 4)); store<u8>(dst + 5, hexDigit(u & 15));
    return dst + 6;
  }
  if (u >= 0xD800 && u <= 0xDFFF) {
    // A lone surrogate: \uXXXX (a pair is handled by the caller).
    store<u8>(dst, 92); store<u8>(dst + 1, 117);
    store<u8>(dst + 2, hexDigit((u >> 12) & 15)); store<u8>(dst + 3, hexDigit((u >> 8) & 15));
    store<u8>(dst + 4, hexDigit((u >> 4) & 15)); store<u8>(dst + 5, hexDigit(u & 15));
    return dst + 6;
  }
  if (u < 0x80) { store<u8>(dst, u); return dst + 1; }
  if (u < 0x800) {
    store<u8>(dst, 0xC0 | (u >> 6));
    store<u8>(dst + 1, 0x80 | (u & 0x3F));
    return dst + 2;
  }
  store<u8>(dst, 0xE0 | (u >> 12));
  store<u8>(dst + 1, 0x80 | ((u >> 6) & 0x3F));
  store<u8>(dst + 2, 0x80 | (u & 0x3F));
  return dst + 3;
}

// JSON-escape a line's UTF-16 units (at p, len units) as UTF-8 bytes at
// dst; returns the bytes written. The caller reserves len*6+16 bytes, the
// worst case (6 bytes per unit) plus the op and the bare-line suffix.
function escapeLineUnits(p: usize, len: i32, dst: usize): i32 {
  let d = dst;
  let i: i32 = 0;
  const splat20 = i16x8.splat(0x20);
  const splat7F = i16x8.splat(0x7F);
  const splatQ = i16x8.splat(0x22);
  const splatBs = i16x8.splat(0x5C);
  const zero = i8x16.splat(0);
  while (i + 8 <= len) {
    const v = v128.load(p + (i << 1));
    const ok = i16x8.bitmask(
      v128.and(
        v128.and(i16x8.ge_s(v, splat20), i16x8.lt_s(v, splat7F)),
        v128.and(i16x8.ne(v, splatQ), i16x8.ne(v, splatBs))
      )
    );
    if (ok == 0xFF) {
      const bytes = i8x16.narrow_i16x8_u(v, zero);
      store<u64>(d, <u64>i64x2.extract_lane(bytes, 0));
      d += 8;
      i += 8;
    } else {
      const u0 = load<u16>(p + (i << 1));
      if (u0 >= 0xD800 && u0 <= 0xDBFF && i + 1 < len) {
        const u1 = load<u16>(p + ((i + 1) << 1));
        if (u1 >= 0xDC00 && u1 <= 0xDFFF) {
          const cp = 0x10000 + ((u0 - 0xD800) << 10) + (u1 - 0xDC00);
          store<u8>(d, 0xF0 | (cp >> 18));
          store<u8>(d + 1, 0x80 | ((cp >> 12) & 0x3F));
          store<u8>(d + 2, 0x80 | ((cp >> 6) & 0x3F));
          store<u8>(d + 3, 0x80 | (cp & 0x3F));
          d += 4;
          i += 2;
          continue;
        }
      }
      d = escapeUnit(p + (i << 1), d);
      i++;
    }
  }
  while (i < len) {
    const u0 = load<u16>(p + (i << 1));
    if (u0 >= 0xD800 && u0 <= 0xDBFF && i + 1 < len) {
      const u1 = load<u16>(p + ((i + 1) << 1));
      if (u1 >= 0xDC00 && u1 <= 0xDFFF) {
        const cp = 0x10000 + ((u0 - 0xD800) << 10) + (u1 - 0xDC00);
        store<u8>(d, 0xF0 | (cp >> 18));
        store<u8>(d + 1, 0x80 | ((cp >> 12) & 0x3F));
        store<u8>(d + 2, 0x80 | ((cp >> 6) & 0x3F));
        store<u8>(d + 3, 0x80 | (cp & 0x3F));
        d += 4;
        i += 2;
        continue;
      }
    }
    d = escapeUnit(p + (i << 1), d);
    i++;
  }
  return <i32>(d - dst);
}

// ---------- patch ----------
// The plan: changes (o, p, dels, ins) quadruples, then hunks over them.
let gChanges: usize = 0;
let gChangesLen: i32 = 0;
let gHunks: usize = 0;
let gHunksLen: i32 = 0;
let gDeleted: i32 = 0;
let gInserted: i32 = 0;

function computePlan(): void {
  const changes = tmpAlloc(<usize>(gN + gM + 2) * 16);
  let changesLen: i32 = 0;
  let o: i32 = 0, p: i32 = 0;
  let deleted: i32 = 0, inserted: i32 = 0;
  for (let r: i32 = 0; r < gRunsLen; r++) {
    const kind = load<i32>(gRuns + (r << 3));
    const count = load<i32>(gRuns + (r << 3) + 4);
    if (kind == KEEP) { o += count; p += count; continue; }
    let ci: i32 = -1;
    if (changesLen > 0) {
      const lo = load<i32>(changes + ((changesLen - 1) * 16));
      const ld = load<i32>(changes + ((changesLen - 1) * 16) + 8);
      const lp = load<i32>(changes + ((changesLen - 1) * 16) + 4);
      const li = load<i32>(changes + ((changesLen - 1) * 16) + 12);
      if (lo + ld == o && lp + li == p) ci = changesLen - 1;
    }
    if (ci < 0) {
      ci = changesLen;
      changesLen++;
      store<i32>(changes + (ci * 16), o);
      store<i32>(changes + (ci * 16) + 4, p);
      store<i32>(changes + (ci * 16) + 8, 0);
      store<i32>(changes + (ci * 16) + 12, 0);
    }
    if (kind == DEL) {
      const q = changes + (ci * 16) + 8;
      store<i32>(q, load<i32>(q) + count);
      o += count;
      deleted += count;
    } else {
      const q = changes + (ci * 16) + 12;
      store<i32>(q, load<i32>(q) + count);
      p += count;
      inserted += count;
    }
  }
  // Hunks: (firstChange, lastChangeExclusive) pairs over the changes array.
  const hunks = tmpAlloc(<usize>(changesLen + 1) * 8);
  let hunksLen: i32 = 0;
  for (let c: i32 = 0; c < changesLen; c++) {
    if (hunksLen > 0) {
      const lastIdx = load<i32>(hunks + ((hunksLen - 1) * 8) + 4) - 1;
      const prevO = load<i32>(changes + (lastIdx * 16));
      const prevD = load<i32>(changes + (lastIdx * 16) + 8);
      const co = load<i32>(changes + (c * 16));
      if (co - (prevO + prevD) <= 2 * CONTEXT) {
        store<i32>(hunks + ((hunksLen - 1) * 8) + 4, c + 1);
        continue;
      }
    }
    store<i32>(hunks + (hunksLen * 8), c);
    store<i32>(hunks + (hunksLen * 8) + 4, c + 1);
    hunksLen++;
  }
  gChanges = changes;
  gChangesLen = changesLen;
  gHunks = hunks;
  gHunksLen = hunksLen;
  gDeleted = deleted;
  gInserted = inserted;
}

// Write one line as the patch writes it (UTF-16 emitter): its op, the
// line, and "\n%\n" when the line had no trailing newline. Returns the
// new cursor.
function pushWritten(out: usize, op: i32, linePtr: usize, lineLen: i32): usize {
  store<u16>(out, <u16>op);
  out += 2;
  memory.copy(out, linePtr, <usize>lineLen << 1);
  out += <usize>lineLen << 1;
  if (lineLen == 0 || load<u16>(linePtr + ((lineLen - 1) << 1)) != 10) {
    store<u16>(out, 10); store<u16>(out + 2, 37); store<u16>(out + 4, 10);
    out += 6;
  }
  return out;
}

// The patch for the plan, written as UTF-16 at outPtr (the solveOne path).
// Returns the patch length in units.
function emitPatchUTF16(oldPtr: usize, newPtr: usize, outPtr: usize): i32 {
  let out = outPtr;
  out = writeStr(out, "makefun-diff/1 old=");
  out += (writeU32(out, gN) << 1);
  out = writeStr(out, " new=");
  out += (writeU32(out, gM) << 1);
  out = writeStr(out, " hunks=");
  out += (writeU32(out, gHunksLen) << 1);
  out = writeStr(out, " deleted=");
  out += (writeU32(out, gDeleted) << 1);
  out = writeStr(out, " inserted=");
  out += (writeU32(out, gInserted) << 1);
  out = writeStr(out, "\n");
  for (let h: i32 = 0; h < gHunksLen; h++) {
    const first = load<i32>(gHunks + (h * 8));
    const last = load<i32>(gHunks + (h * 8) + 4) - 1;
    const fO = load<i32>(gChanges + (first * 16));
    const fP = load<i32>(gChanges + (first * 16) + 4);
    const lO = load<i32>(gChanges + (last * 16));
    const lD = load<i32>(gChanges + (last * 16) + 8);
    const lP = load<i32>(gChanges + (last * 16) + 4);
    const lI = load<i32>(gChanges + (last * 16) + 12);
    const oldStart = fO - CONTEXT < 0 ? 0 : fO - CONTEXT;
    const newStart = fP - (fO - oldStart);
    let after: i32 = CONTEXT;
    if (gN - (lO + lD) < after) after = gN - (lO + lD);
    const oldEnd = lO + lD + after;
    const newEnd = lP + lI + after;
    out = writeStr(out, "@ ");
    out += (writeU32(out, oldStart + 1) << 1);
    out = writeStr(out, " ");
    out += (writeU32(out, oldEnd - oldStart) << 1);
    out = writeStr(out, " ");
    out += (writeU32(out, newStart + 1) << 1);
    out = writeStr(out, " ");
    out += (writeU32(out, newEnd - newStart) << 1);
    out = writeStr(out, "\n");
    let at = oldStart;
    for (let c: i32 = first; c <= last; c++) {
      const co = load<i32>(gChanges + (c * 16));
      const cp = load<i32>(gChanges + (c * 16) + 4);
      const cd = load<i32>(gChanges + (c * 16) + 8);
      const ci = load<i32>(gChanges + (c * 16) + 12);
      for (; at < co; at++) {
        const rec = gRecA + (at << 3);
        out = pushWritten(out, 61, oldPtr + (load<i32>(rec) << 1), load<i32>(rec + 4));
      }
      for (let i: i32 = 0; i < cd; i++) {
        const rec = gRecA + ((co + i) << 3);
        out = pushWritten(out, 45, oldPtr + (load<i32>(rec) << 1), load<i32>(rec + 4));
      }
      for (let i: i32 = 0; i < ci; i++) {
        const rec = gRecB + ((cp + i) << 3);
        out = pushWritten(out, 43, newPtr + (load<i32>(rec) << 1), load<i32>(rec + 4));
      }
      at = co + cd;
    }
    for (; at < oldEnd; at++) {
      const rec = gRecA + (at << 3);
      out = pushWritten(out, 61, oldPtr + (load<i32>(rec) << 1), load<i32>(rec + 4));
    }
  }
  return <i32>((out - outPtr) >> 1);
}

// One line as the patch writes it, as JSON-escaped bytes straight into the
// answers buffer: its op byte, the line escaped, and "\n%\n" (escaped) when
// the line had no trailing newline.
function emitLineJSON(op: i32, textPtr: usize, start: i32, len: i32): void {
  const dst = ansReserve(len * 6 + 16);
  let d = dst;
  store<u8>(d, op);
  d += 1;
  d += <usize>escapeLineUnits(textPtr + (start << 1), len, d);
  if (len == 0 || load<u16>(textPtr + ((start + len - 1) << 1)) != 10) {
    store<u8>(d, 92); store<u8>(d + 1, 110); store<u8>(d + 2, 37); store<u8>(d + 3, 92); store<u8>(d + 4, 110);
    d += 5;
  }
  gAnsLen += <i32>(d - dst);
}

// The patch for the plan, written as JSON-escaped bytes straight into the
// answers buffer (the solveAll path). No UTF-16 patch buffer, no separate
// escape pass.
function emitPatchJSON(oldPtr: usize, newPtr: usize): void {
  ansPutStr("makefun-diff/1 old=");
  ansPutU32(gN);
  ansPutStr(" new=");
  ansPutU32(gM);
  ansPutStr(" hunks=");
  ansPutU32(gHunksLen);
  ansPutStr(" deleted=");
  ansPutU32(gDeleted);
  ansPutStr(" inserted=");
  ansPutU32(gInserted);
  ansPutByte(92); ansPutByte(110); // the patch's newline, JSON-escaped
  for (let h: i32 = 0; h < gHunksLen; h++) {
    const first = load<i32>(gHunks + (h * 8));
    const last = load<i32>(gHunks + (h * 8) + 4) - 1;
    const fO = load<i32>(gChanges + (first * 16));
    const fP = load<i32>(gChanges + (first * 16) + 4);
    const lO = load<i32>(gChanges + (last * 16));
    const lD = load<i32>(gChanges + (last * 16) + 8);
    const lP = load<i32>(gChanges + (last * 16) + 4);
    const lI = load<i32>(gChanges + (last * 16) + 12);
    const oldStart = fO - CONTEXT < 0 ? 0 : fO - CONTEXT;
    const newStart = fP - (fO - oldStart);
    let after: i32 = CONTEXT;
    if (gN - (lO + lD) < after) after = gN - (lO + lD);
    const oldEnd = lO + lD + after;
    const newEnd = lP + lI + after;
    ansPutStr("@ ");
    ansPutU32(oldStart + 1);
    ansPutByte(32);
    ansPutU32(oldEnd - oldStart);
    ansPutByte(32);
    ansPutU32(newStart + 1);
    ansPutByte(32);
    ansPutU32(newEnd - newStart);
    ansPutByte(92); ansPutByte(110); // the patch's newline, JSON-escaped
    let at = oldStart;
    for (let c: i32 = first; c <= last; c++) {
      const co = load<i32>(gChanges + (c * 16));
      const cp = load<i32>(gChanges + (c * 16) + 4);
      const cd = load<i32>(gChanges + (c * 16) + 8);
      const ci = load<i32>(gChanges + (c * 16) + 12);
      for (; at < co; at++) {
        const rec = gRecA + (at << 3);
        emitLineJSON(61, oldPtr, load<i32>(rec), load<i32>(rec + 4));
      }
      for (let i: i32 = 0; i < cd; i++) {
        const rec = gRecA + ((co + i) << 3);
        emitLineJSON(45, oldPtr, load<i32>(rec), load<i32>(rec + 4));
      }
      for (let i: i32 = 0; i < ci; i++) {
        const rec = gRecB + ((cp + i) << 3);
        emitLineJSON(43, newPtr, load<i32>(rec), load<i32>(rec + 4));
      }
      at = co + cd;
    }
    for (; at < oldEnd; at++) {
      const rec = gRecA + (at << 3);
      emitLineJSON(61, oldPtr, load<i32>(rec), load<i32>(rec + 4));
    }
  }
}

// ---------- diffCore + solveOne ----------
// The patch for one case: old/new as UTF-16 at (oldPtr, oldLen) /
// (newPtr, newLen) units. asJSON writes JSON-escaped bytes to the answers
// buffer and returns 0; otherwise writes UTF-16 at outPtr and returns its
// length in units.
function diffCore(oldPtr: usize, oldLen: i32, newPtr: usize, newLen: i32, outPtr: usize, asJSON: bool): i32 {
  const mark0 = tmpMark();
  gN = tokenize(oldPtr, oldLen);
  gA = gTokHash; gRecA = gTokRec;
  gM = tokenize(newPtr, newLen);
  gB = gTokHash; gRecB = gTokRec;
  cntBuild();
  let prefix: i32 = 0;
  while (prefix < gN && prefix < gM && load<u64>(gA + (prefix << 3)) == load<u64>(gB + (prefix << 3))) prefix++;
  let suffix: i32 = 0;
  while (suffix < gN - prefix && suffix < gM - prefix && load<u64>(gA + ((gN - 1 - suffix) << 3)) == load<u64>(gB + ((gM - 1 - suffix) << 3))) suffix++;
  const n0 = gN - prefix - suffix;
  const m0 = gM - prefix - suffix;
  runsReset();
  if (prefix > 0) runsPush(KEEP, prefix);
  if (n0 == 0 && m0 == 0) {
    // nothing
  } else if (n0 == 0) {
    runsPush(INS, m0);
  } else if (m0 == 0) {
    runsPush(DEL, n0);
  } else {
    anchoredRuns(prefix, prefix, n0, m0, ANCHOR_MIN);
  }
  if (suffix > 0) runsPush(KEEP, suffix);
  computePlan();
  let ret: i32 = 0;
  if (asJSON) {
    emitPatchJSON(oldPtr, newPtr);
  } else {
    ret = emitPatchUTF16(oldPtr, newPtr, outPtr);
  }
  tmpReset(mark0);
  return ret;
}

// One case's patch buffer (perm region, reused across calls, grown as needed).
let gPatchBuf: usize = 0;
let gPatchCap: i32 = 0;
function patchBufFor(needUnits: i32): usize {
  if (needUnits > gPatchCap) {
    gPatchCap = needUnits + 1024;
    gPatchBuf = permAlloc(<usize>gPatchCap << 1);
  }
  return gPatchBuf;
}

// solveOne: patch for one case; inputs are UTF-16 at the given pointers.
// Returns the patch pointer (UTF-16); its length in units via getOutLen().
export function solveOne(oldPtr: usize, oldLen: i32, newPtr: usize, newLen: i32): usize {
  ensureInit();
  const out = patchBufFor(oldLen + newLen + 1024);
  gOutLen = diffCore(oldPtr, oldLen, newPtr, newLen, out, false);
  return out;
}

export function getOutLen(): i32 { return gOutLen; }

// ---------- JSON input ----------
// The cases file: [{"id":"...","input":{"old":"...","new":"..."}}]
// A token scanner over the raw JSON bytes. Strings are decoded to UTF-16;
// everything else is skipped structurally. The parser trusts the file to be
// valid JSON (it is the generator's output), but handles every escape form.
let gJsonEnd: usize = 0;
let gDecLen: i32 = 0; // units decoded by the last decodeString
let gKeyBuf: usize = 0;
let gCaseOldPtr: usize = 0;
let gCaseOldLen: i32 = 0;
let gCaseNewPtr: usize = 0;
let gCaseNewLen: i32 = 0;

function skipWs(p: usize): usize {
  while (p < gJsonEnd) {
    const c = load<u8>(p);
    if (c == 32 || c == 9 || c == 10 || c == 13) p++;
    else break;
  }
  return p;
}

// Decode the string at p (opening '"') into out (u16 units). Returns the
// pointer just past the closing quote; the unit count lands in gDecLen.
function decodeString(p: usize, out: usize): usize {
  p += 1;
  let u = out;
  const splatBs = i8x16.splat(92);
  const splatQt = i8x16.splat(34);
  const splatZero = i8x16.splat(0);
  while (true) {
    const rem = <i32>(gJsonEnd - p);
    if (rem >= 16) {
      const chunk = v128.load(p);
      const special = i8x16.bitmask(i8x16.eq(chunk, splatBs)) | i8x16.bitmask(i8x16.eq(chunk, splatQt)) | i8x16.bitmask(i8x16.lt_s(chunk, splatZero));
      if (special == 0) {
        const lo = i16x8.extend_low_i8x16_u(chunk);
        const hi = i16x8.extend_high_i8x16_u(chunk);
        v128.store(u, lo);
        v128.store(u + 16, hi);
        u += 32;
        p += 16;
        continue;
      }
    }
    const c = load<u8>(p);
    if (c == 34) { p += 1; break; }
    if (c == 92) {
      const e = load<u8>(p + 1);
      if (e == 110) { store<u16>(u, 10); u += 2; p += 2; }
      else if (e == 114) { store<u16>(u, 13); u += 2; p += 2; }
      else if (e == 116) { store<u16>(u, 9); u += 2; p += 2; }
      else if (e == 98) { store<u16>(u, 8); u += 2; p += 2; }
      else if (e == 102) { store<u16>(u, 12); u += 2; p += 2; }
      else if (e == 34) { store<u16>(u, 34); u += 2; p += 2; }
      else if (e == 92) { store<u16>(u, 92); u += 2; p += 2; }
      else if (e == 47) { store<u16>(u, 47); u += 2; p += 2; }
      else if (e == 117) {
        let v: i32 = 0;
        for (let k: i32 = 0; k < 4; k++) {
          const d = load<u8>(p + 2 + k);
          let hv: i32;
          if (d >= 48 && d <= 57) hv = d - 48;
          else if (d >= 97 && d <= 102) hv = d - 87;
          else hv = d - 55;
          v = (v << 4) | hv;
        }
        store<u16>(u, <u16>v);
        u += 2;
        p += 6;
      } else unreachable();
    } else if (c < 128) {
      store<u16>(u, c);
      u += 2;
      p += 1;
    } else {
      if (c >= 0xC2 && c <= 0xDF) {
        const c2 = load<u8>(p + 1);
        store<u16>(u, <u16>(((c & 0x1F) << 6) | (c2 & 0x3F)));
        u += 2; p += 2;
      } else if (c >= 0xE0 && c <= 0xEF) {
        const c2 = load<u8>(p + 1), c3 = load<u8>(p + 2);
        store<u16>(u, <u16>(((c & 0x0F) << 12) | ((c2 & 0x3F) << 6) | (c3 & 0x3F)));
        u += 2; p += 3;
      } else if (c >= 0xF0 && c <= 0xF7) {
        const c2 = load<u8>(p + 1), c3 = load<u8>(p + 2), c4 = load<u8>(p + 3);
        let cp: i32 = ((c & 0x07) << 18) | ((c2 & 0x3F) << 12) | ((c3 & 0x3F) << 6) | (c4 & 0x3F);
        cp -= 0x10000;
        store<u16>(u, <u16>(0xD800 + (cp >> 10)));
        store<u16>(u + 2, <u16>(0xDC00 + (cp & 0x3FF)));
        u += 4; p += 4;
      } else unreachable();
    }
  }
  gDecLen = <i32>((u - out) >> 1);
  return p;
}

// Skip the string at p (opening '"'); returns past the closing quote.
function skipString(p: usize): usize {
  p += 1;
  const splatBs = i8x16.splat(92);
  const splatQt = i8x16.splat(34);
  while (true) {
    const rem = <i32>(gJsonEnd - p);
    if (rem >= 16) {
      const chunk = v128.load(p);
      const special = i8x16.bitmask(i8x16.eq(chunk, splatBs)) | i8x16.bitmask(i8x16.eq(chunk, splatQt));
      if (special == 0) { p += 16; continue; }
      p += ctz(special);
    }
    const c = load<u8>(p);
    if (c == 34) return p + 1;
    if (c == 92) {
      const e = load<u8>(p + 1);
      if (e == 117) p += 6; else p += 2;
    } else {
      p += 1;
    }
  }
}

// Skip one JSON value starting at p; returns past it.
function skipValue(p: usize): usize {
  const c = load<u8>(p);
  if (c == 34) return skipString(p);
  if (c == 123) {
    p += 1;
    p = skipWs(p);
    if (load<u8>(p) == 125) return p + 1;
    while (true) {
      p = skipString(p);
      p = skipWs(p);
      p += 1; // ':'
      p = skipWs(p);
      p = skipValue(p);
      p = skipWs(p);
      if (load<u8>(p) == 44) { p += 1; p = skipWs(p); continue; }
      return p + 1;
    }
  }
  if (c == 91) {
    p += 1;
    p = skipWs(p);
    if (load<u8>(p) == 93) return p + 1;
    while (true) {
      p = skipValue(p);
      p = skipWs(p);
      if (load<u8>(p) == 44) { p += 1; p = skipWs(p); continue; }
      return p + 1;
    }
  }
  while (p < gJsonEnd) {
    const d = load<u8>(p);
    if (d == 44 || d == 125 || d == 93 || d == 32 || d == 9 || d == 10 || d == 13) break;
    p += 1;
  }
  return p;
}

// Parse one object at p (opening '{'); string values under the keys "old"
// and "new" are decoded into the case buffers. Returns past the '}'.
function parseObject(p: usize): usize {
  p += 1;
  p = skipWs(p);
  if (load<u8>(p) == 125) return p + 1;
  while (true) {
    p = decodeString(p, gKeyBuf);
    const keyLen = gDecLen;
    p = skipWs(p);
    p += 1; // ':'
    p = skipWs(p);
    const isOld = keyLen == 3 && load<u16>(gKeyBuf) == 0x6F && load<u16>(gKeyBuf + 2) == 0x6C && load<u16>(gKeyBuf + 4) == 0x64;
    const isNew = keyLen == 3 && load<u16>(gKeyBuf) == 0x6E && load<u16>(gKeyBuf + 2) == 0x65 && load<u16>(gKeyBuf + 4) == 0x77;
    if (isOld || isNew) {
      // The decode buffer is sized to the rest of the file (an upper bound
      // on the unit count); the arena is reset per case, so the over-size
      // costs address space, not time — a pre-scan to size it exactly cost
      // more in steady-state time than the memory growth ever did.
      const buf = tmpAlloc((gJsonEnd - p) << 1);
      p = decodeString(p, buf);
      if (isOld) { gCaseOldPtr = buf; gCaseOldLen = gDecLen; }
      else { gCaseNewPtr = buf; gCaseNewLen = gDecLen; }
    } else if (load<u8>(p) == 34) {
      p = skipString(p);
    } else if (load<u8>(p) == 123) {
      p = parseObject(p);
    } else {
      p = skipValue(p);
    }
    p = skipWs(p);
    if (load<u8>(p) == 44) { p += 1; p = skipWs(p); continue; }
    return p + 1;
  }
}

// ---------- solveAll + exports ----------
// The whole cases.json in, answers.json out. Returns the answers pointer
// (bytes); its length via getOutLen(). Each case's patch is emitted as
// JSON-escaped bytes straight into the answers buffer by diffCore, between
// the opening and closing quotes written here.
export function solveAll(jsonPtr: usize, jsonLen: i32): usize {
  ensureInit();
  gJsonEnd = jsonPtr + <usize>jsonLen;
  if (gKeyBuf == 0) gKeyBuf = permAlloc(512);
  const ansInit: i32 = jsonLen >> 2 > 1024 ? jsonLen >> 2 : 1024;
  gAnsPtr = permAlloc(<usize>ansInit);
  gAnsCap = ansInit;
  gAnsLen = 0;
  ansPutByte(91); // '['
  let p = skipWs(jsonPtr);
  p += 1; // '['
  let first: bool = true;
  while (true) {
    p = skipWs(p);
    if (load<u8>(p) == 93) break; // ']'
    gCaseOldPtr = 0; gCaseOldLen = 0; gCaseNewPtr = 0; gCaseNewLen = 0;
    const mark0 = tmpMark();
    p = parseObject(p);
    if (!first) ansPutByte(44); // ','
    first = false;
    ansPutByte(34); // '"'
    diffCore(gCaseOldPtr, gCaseOldLen, gCaseNewPtr, gCaseNewLen, 0, true);
    ansPutByte(34); // '"'
    tmpReset(mark0);
    p = skipWs(p);
    if (load<u8>(p) == 44) { p += 1; continue; }
    break;
  }
  ansPutByte(93); // ']'
  gOutLen = gAnsLen;
  return gAnsPtr;
}

// Reserve n bytes in the perm region for JS to write input into; returns the pointer.
export function reserve(n: i32): usize {
  ensureInit();
  return permAlloc(<usize>n);
}

// Reserve n bytes in the tmp region (freed by tmpResetAll); for solveOne's inputs.
export function tmpReserve(n: i32): usize {
  ensureInit();
  return tmpAlloc(<usize>n);
}

// Free all tmp allocations (the solveOne inputs of the last call).
export function tmpResetAll(): void {
  ensureInit();
  tmpPtr = tmpBase;
}
