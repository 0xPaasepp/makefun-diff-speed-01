// solve.js — WASM exact Myers diff (makefun-diff 1.0.0 compatible).
// run(input) answers one case; runBatch(jsonBuffer) answers a whole
// cases.json in-module (zero-copy: the JSON is never parsed in JS);
// runBatchFile(path) reads the file straight into the WASM memory.
import { readFileSync, openSync, readSync, closeSync, fstatSync } from 'node:fs';

const wasmBuf = readFileSync(new URL('./solve.wasm', import.meta.url));
const mod = new WebAssembly.Module(wasmBuf);
const instance = new WebAssembly.Instance(mod, { env: { abort() { throw new Error('wasm abort'); } } });
const ex = instance.exports;
const memory = ex.memory;
let memU8 = new Uint8Array(memory.buffer);
function refreshMem() {
  if (memU8.buffer !== memory.buffer) memU8 = new Uint8Array(memory.buffer);
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldBuf = Buffer.from(input.old, 'utf16le');
  const newBuf = Buffer.from(input.new, 'utf16le');
  ex.tmpResetAll();
  const oldPtr = ex.tmpReserve(oldBuf.length);
  refreshMem();
  memU8.set(oldBuf, oldPtr);
  const newPtr = ex.tmpReserve(newBuf.length);
  refreshMem();
  memU8.set(newBuf, newPtr);
  const patchPtr = ex.solveOne(oldPtr, oldBuf.length / 2, newPtr, newBuf.length / 2);
  const patchLen = ex.getOutLen();
  refreshMem();
  return Buffer.from(memU8.buffer, patchPtr, patchLen * 2).toString('utf16le');
}

/** The answers.json bytes for a whole cases.json buffer, via the in-module JSON path. */
export function runBatch(jsonBuf) {
  const ptr = ex.reserve(jsonBuf.length);
  refreshMem();
  memU8.set(jsonBuf, ptr);
  const outPtr = ex.solveAll(ptr, jsonBuf.length);
  const outLen = ex.getOutLen();
  refreshMem();
  return Buffer.from(memU8.buffer, outPtr, outLen);
}

/** The answers.json bytes for a cases.json file, read straight into WASM memory (no JS Buffer copy). */
export function runBatchFile(path) {
  const fd = openSync(path, 'r');
  try {
    const size = fstatSync(fd).size;
    const ptr = ex.reserve(size);
    refreshMem();
    let off = 0;
    while (off < size) {
      const n = readSync(fd, memU8, ptr + off, size - off, null);
      if (n <= 0) break;
      off += n;
    }
    if (off !== size) throw new Error('makefun-diff: short read of cases.json');
    const outPtr = ex.solveAll(ptr, size);
    const outLen = ex.getOutLen();
    refreshMem();
    return Buffer.from(memU8.buffer, outPtr, outLen);
  } finally {
    closeSync(fd);
  }
}
