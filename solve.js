// A faster drop-in for makefun-diff 1.0.0.
//
// run(input) returns exactly makefun-diff 1.0.0's diffPatch({ old, new }) for
// every input: the same line splitting, the same greedy Myers search with
// make.fun's deletion tie-break, and the same patch text. It is faster
// because it never builds the reference's per-step path objects: lines are
// interned to small integers once per case, the search keeps one furthest-x
// value per diagonal in flat Int32Arrays, and the edit script is rebuilt
// from those values afterwards.
//
// Pure stdlib, no dependencies, no I/O, no state kept between calls.

/** The op of a kept, a deleted and an inserted line, as the patch writes them. */
const KEEP = 0;
const DEL = 1;
const INS = 2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  let idx;
  while ((idx = text.indexOf('\n', start)) !== -1) {
    lines.push(text.slice(start, idx + 1));
    start = idx + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/**
 * The runs [{ kind, count }] of the edit script of the middle slices
 * A[off .. off+n) into B[off .. off+m): Myers's greedy search from the
 * first lines, keeping on each diagonal the path reaching furthest into the
 * old text, taking the deletion when a deletion and an insertion reach the
 * same point, never moving past either text's end, pruning no edge
 * diagonal, and following every run of lines equal in both as far as it
 * goes; the first path to reach both ends is the script.
 *
 * Vs[d] holds the furthest old position reached on each diagonal k after d
 * edits and its snake, at index k + d; -2 marks a diagonal unreached.
 * The search stores only those furthest positions (one integer per
 * diagonal per d) and rebuilds the script from them afterwards, which is
 * the same script: each step's move is re-decided from the same stored
 * values with the same tie-break.
 */
function myersRuns(A, B, off, n, m) {
  // The middle slices as their own arrays, each with a sentinel past its
  // end that matches nothing (line ids are >= 0, the sentinels differ from
  // each other): a snake then needs no bounds checks, it stops at a
  // sentinel exactly where the end of a text would stop it.
  const Am = new Int32Array(n + 1);
  Am.set(A.subarray(off, off + n));
  Am[n] = -3;
  const Bm = new Int32Array(m + 1);
  Bm.set(B.subarray(off, off + m));
  Bm[m] = -4;
  const Vs = [];
  // d = 0: the snake from (-1, -1) along diagonal 0.
  let x = -1;
  let y = -1;
  while (Am[x + 1] === Bm[y + 1]) { x++; y++; }
  let cur = new Int32Array(1);
  cur[0] = x;
  Vs.push(cur);
  let D = 0;
  let kf = 0;
  let done = x === n - 1 && y === m - 1;
  for (let d = 1; !done && d <= n + m; d++) {
    const prev = Vs[d - 1];
    cur = new Int32Array(2 * d + 1);
    // j = k + d runs 0, 2, 4, ... 2d as k runs -d, -d+2, ... d.
    // The d-1 diagonals the move comes from sit at prev[j - 2] (k - 1, a
    // deletion) and prev[j] (k + 1, an insertion); the guards keep both
    // reads inside prev, whose slots a diagonal never reached stay -2.
    for (let k = -d, j = 0; k <= d; k += 2, j += 2) {
      let byDel = -2;
      let byIns = -2;
      if (j > 0) {
        const v = prev[j - 2];
        if (v !== -2 && v + 1 < n) byDel = v + 1;
      }
      if (j < 2 * d) {
        const v = prev[j];
        if (v !== -2 && v - k < m) byIns = v;
      }
      if (byDel === -2 && byIns === -2) {
        cur[j] = -2;
        continue;
      }
      // make.fun's tie-break: the deletion when both reach one point.
      let xx = byDel >= byIns ? byDel : byIns;
      let yy = xx - k;
      while (Am[xx + 1] === Bm[yy + 1]) { xx++; yy++; }
      cur[j] = xx;
      if (xx === n - 1 && yy === m - 1) {
        D = d;
        kf = k;
        done = true;
        break;
      }
    }
    Vs.push(cur);
  }
  if (!done) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the stored furthest positions back from (D, kf), re-deciding each
  // step's move from the same values with the same tie-break, and collect
  // the ops in reverse.
  const kinds = [];
  const counts = [];
  let k = kf;
  x = Vs[D][k + D];
  for (let d = D; d >= 1; d--) {
    const prev = Vs[d - 1];
    const iR = k + d - 2;
    const iA = k + d;
    let byDel = -2;
    let byIns = -2;
    if (iR >= 0 && iR < prev.length) {
      const v = prev[iR];
      if (v !== -2 && v + 1 < n) byDel = v + 1;
    }
    if (iA >= 0 && iA < prev.length) {
      const v = prev[iA];
      if (v !== -2 && v - k < m) byIns = v;
    }
    const isDel = byDel >= byIns;
    const x0 = isDel ? byDel : byIns;
    const snake = x - x0;
    if (snake > 0) {
      kinds.push(KEEP);
      counts.push(snake);
    }
    kinds.push(isDel ? DEL : INS);
    counts.push(1);
    const kPrev = isDel ? k - 1 : k + 1;
    x = prev[kPrev + d - 1];
    k = kPrev;
  }
  // The d = 0 snake, from (-1, -1) to the point the walk ends on.
  if (x + 1 > 0) {
    kinds.push(KEEP);
    counts.push(x + 1);
  }
  // Reverse, merging runs of one kind (a deletion and an insertion run
  // separated by a snake of length zero are one run, as in the reference).
  const runs = [];
  for (let i = kinds.length - 1; i >= 0; i--) {
    const kind = kinds[i];
    const count = counts[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** A line as the patch writes it, pushed as pieces (no per-line string built): its op, the line, a newline, and "%" on a line of its own when it had none. */
function pushWritten(out, op, line) {
  if (line.endsWith('\n')) out.push(op, line);
  else out.push(op, line, '\n%\n');
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  // Intern every distinct line to a small integer, once per case, so the
  // search compares integers instead of strings. The map is fresh per
  // call: nothing is cached from one case to the next.
  const ids = new Map();
  const A = new Int32Array(n);
  const B = new Int32Array(m);
  let next = 0;
  for (let i = 0; i < n; i++) {
    const s = a[i];
    let id = ids.get(s);
    if (id === undefined) {
      id = next++;
      ids.set(s, id);
    }
    A[i] = id;
  }
  for (let j = 0; j < m; j++) {
    const s = b[j];
    let id = ids.get(s);
    if (id === undefined) {
      id = next++;
      ids.set(s, id);
    }
    B[j] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const n0 = n - prefix - suffix;
  const m0 = m - prefix - suffix;

  // The runs of the edit script of the middle slices.
  let mid;
  if (n0 === 0 && m0 === 0) mid = [];
  else if (n0 === 0) mid = [{ kind: INS, count: m0 }];
  else if (m0 === 0) mid = [{ kind: DEL, count: n0 }];
  else mid = myersRuns(A, B, prefix, n0, m0);

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of mid) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * 3) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushWritten(out, '=', a[at]);
      for (let i = 0; i < c.dels; i++) pushWritten(out, '-', a[c.o + i]);
      for (let i = 0; i < c.ins; i++) pushWritten(out, '+', b[c.p + i]);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushWritten(out, '=', a[at]);
  }
  return out.join('');
}
