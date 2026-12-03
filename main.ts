// Deterministic nonogram solver: bitset line DP, propagation, full probing, then cell DFS.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const MAX_N = 70;
const MAX_STATES = 4096;
const MAX_BLOCKS = 36;
const STATE_WORDS = MAX_STATES >> 3;
const COUNT_CAP = 1000000;

function parseClue(line) {
  const s = line.trim();
  if (s === '' || s === '0') return [];
  return s.split(/\s+/).map(Number);
}

function clueOf(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run !== 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run !== 0) out.push(run);
  return out;
}

function sameClue(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function createSolver(width, height, rows, cols) {
  const size = width * height;
  const lineCount = height + width;
  const maxLine = width > height ? width : height;

  const blockStride = MAX_BLOCKS + 1;
  const forwardL = new Uint32Array((MAX_N + 1) * blockStride);
  const forwardM = new Uint32Array((MAX_N + 1) * blockStride);
  const forwardH = new Uint32Array((MAX_N + 1) * blockStride);
  const forwardMin = new Int32Array(MAX_N + 1);
  const forwardMax = new Int32Array(MAX_N + 1);
  const backLA = new Uint32Array(blockStride);
  const backMA = new Uint32Array(blockStride);
  const backHA = new Uint32Array(blockStride);
  const backLB = new Uint32Array(blockStride);
  const backMB = new Uint32Array(blockStride);
  const backHB = new Uint32Array(blockStride);
  const maskL = new Uint32Array(lineCount * blockStride);
  const maskM = new Uint32Array(lineCount * blockStride);
  const maskH = new Uint32Array(lineCount * blockStride);
  const compL = new Uint32Array(lineCount * blockStride);
  const compM = new Uint32Array(lineCount * blockStride);
  const compH = new Uint32Array(lineCount * blockStride);
  const canFill = new Uint8Array(MAX_N);
  const canEmpty = new Uint8Array(MAX_N);
  const lineAmbiguous = new Int32Array(lineCount);
  const lineFirst = new Int32Array(lineCount);
  const lineWide = new Uint8Array(lineCount);

  const changeIndex = new Int32Array(MAX_N);
  const changeValue = new Uint8Array(MAX_N);
  const queue = new Int32Array(lineCount + size + 8);
  const inQueue = new Uint8Array(lineCount);
  const seedBuffer = new Int32Array(2 * size + lineCount + 8);

  const probeFilled = new Int8Array(size);
  const probeEmpty = new Int8Array(size);
  const forcedIndex = new Int32Array(size);
  const forcedValue = new Uint8Array(size);
  const choiceFirst = new Int8Array(size);
  const choiceSecond = new Int8Array(size);
  const stats = { propagate: 0, analyze: 0, probeRounds: 0, probeTests: 0, forced: 0, dfs: 0 };
  const WORK_BUDGET = 160000;
  let budgetExceeded = false;
  const eligible = new Uint8Array(size);
  const testedRow = new Int32Array(size);
  const testedCol = new Int32Array(size);
  const lineVersion = new Int32Array(lineCount);
  const lineCounts = new Int32Array(lineCount);
  const countMemo = new Int32Array((MAX_BLOCKS + 1) * (MAX_N + 1));

  function lineClue(id) {
    return id < height ? rows[id] : cols[id - height];
  }

  function lineLength(id) {
    return id < height ? width : height;
  }

  function lineCell(id, p) {
    return id < height ? id * width + p : p * width + (id - height);
  }

  for (let id = 0; id < lineCount; id++) {
    const clue = lineClue(id);
    const base = id * blockStride;
    for (let j = 0; j < clue.length; j++) {
      const length = clue[j];
      const k = base + j;
      if (length >= 32) lineWide[id] = 1;
      maskL[k] = length >= 32 ? 0xffffffff : (1 << length) - 1;
      maskM[k] = length >= 64 ? 0xffffffff : length > 32 ? (1 << (length - 32)) - 1 : 0;
      maskH[k] = length > 64 ? (1 << (length - 64)) - 1 : 0;
      if (length < 32) compL[k] = 1 << length;
      else if (length < 64) compM[k] = 1 << (length - 32);
      else compH[k] = 1 << (length - 64);
    }
  }

  function analyze(grid, id, track) {
    const n = lineLength(id);
    const clue = lineClue(id);
    const blocks = clue.length;
    const stride = n + 2;
    const endState = blocks * stride;
    const finalRun = blocks === 0 ? endState : (blocks - 1) * stride + clue[blocks - 1];
    const cellBase = id < height ? id * width : id - height;

    const f0 = 0;
    forwardBits.fill(0, f0, f0 + STATE_WORDS);
    forwardBits[0] |= 1;
    forwardList[0] = 0;
    forwardLen[0] = 1;
    if (track) forwardCounts[0] = 1;

    for (let p = 0; p < n; p++) {
      const index = id < height ? cellBase + p : p * width + cellBase;
      const value = grid[index];
      const curLen = forwardLen[p];
      const curOff = p * MAX_STATES;
      const nextOff = (p + 1) * MAX_STATES;
      const nextBitOff = (p + 1) * STATE_WORDS;
      forwardBits.fill(0, nextBitOff, nextBitOff + STATE_WORDS);
      let nextLen = 0;

      for (let k = 0; k < curLen; k++) {
        const state = forwardList[curOff + k];
        const j = (state / stride) | 0;
        const t = state - j * stride;
        if (value !== FILLED) {
          let nx = -1;
          if (t === 0) nx = state;
          else if (j < blocks && t === clue[j]) nx = (j + 1) * stride;
          if (nx >= 0) {
            const byte = nextBitOff + (nx >> 3);
            const bit = 1 << (nx & 7);
            if ((forwardBits[byte] & bit) === 0) {
              forwardBits[byte] |= bit;
              forwardList[nextOff + nextLen++] = nx;
              if (track) forwardCounts[nextOff + nx] = forwardCounts[curOff + state];
            } else if (track) {
              let c = forwardCounts[nextOff + nx] + forwardCounts[curOff + state];
              if (c > COUNT_CAP) c = COUNT_CAP;
              forwardCounts[nextOff + nx] = c;
            }
          }
        }
        if (value !== EMPTY && j < blocks) {
          let nx = -1;
          if (t === 0) nx = j * stride + 1;
          else if (t < clue[j]) nx = state + 1;
          if (nx >= 0) {
            const byte = nextBitOff + (nx >> 3);
            const bit = 1 << (nx & 7);
            if ((forwardBits[byte] & bit) === 0) {
              forwardBits[byte] |= bit;
              forwardList[nextOff + nextLen++] = nx;
              if (track) forwardCounts[nextOff + nx] = forwardCounts[curOff + state];
            } else if (track) {
              let c = forwardCounts[nextOff + nx] + forwardCounts[curOff + state];
              if (c > COUNT_CAP) c = COUNT_CAP;
              forwardCounts[nextOff + nx] = c;
            }
          }
        }
      }
      forwardLen[p + 1] = nextLen;
    }

    canFillBits.fill(0);
    canEmptyBits.fill(0);
    backBitsA.fill(0);
    backBitsB.fill(0);
    let curBits = backBitsA;
    let nextBits = backBitsB;
    let curList = backListA;
    let nextList = backListB;
    let curCounts = backCountsA;
    let nextCounts = backCountsB;

    curBits[endState >> 3] |= 1 << (endState & 7);
    curList[0] = endState;
    curCounts[endState] = 1;
    let curLen = 1;
    if (finalRun !== endState) {
      curBits[finalRun >> 3] |= 1 << (finalRun & 7);
      curList[curLen] = finalRun;
      curCounts[finalRun] = 1;
      curLen++;
    }

    for (let p = n - 1; p >= 0; p--) {
      const index = id < height ? cellBase + p : p * width + cellBase;
      const value = grid[index];
      nextBits.fill(0);
      let nextLen = 0;

      for (let k = 0; k < curLen; k++) {
        const state = curList[k];
        const count = curCounts[state];
        const j = (state / stride) | 0;
        const t = state - j * stride;

        if (value !== FILLED && t === 0) {
          let pred = state;
          let byte = pred >> 3;
          let bit = 1 << (pred & 7);
          if ((nextBits[byte] & bit) === 0) {
            nextBits[byte] |= bit;
            nextList[nextLen++] = pred;
            nextCounts[pred] = count;
          } else {
            let c = nextCounts[pred] + count;
            if (c > COUNT_CAP) c = COUNT_CAP;
            nextCounts[pred] = c;
          }
          if (j > 0) {
            pred = (j - 1) * stride + clue[j - 1];
            byte = pred >> 3;
            bit = 1 << (pred & 7);
            if ((nextBits[byte] & bit) === 0) {
              nextBits[byte] |= bit;
              nextList[nextLen++] = pred;
              nextCounts[pred] = count;
            } else {
              let c = nextCounts[pred] + count;
              if (c > COUNT_CAP) c = COUNT_CAP;
              nextCounts[pred] = c;
            }
          }
        }

        if (value !== EMPTY && t > 0) {
          let pred;
          if (t === 1) pred = j * stride;
          else pred = state - 1;
          const byte = pred >> 3;
          const bit = 1 << (pred & 7);
          if ((nextBits[byte] & bit) === 0) {
            nextBits[byte] |= bit;
            nextList[nextLen++] = pred;
            nextCounts[pred] = count;
          } else {
            let c = nextCounts[pred] + count;
            if (c > COUNT_CAP) c = COUNT_CAP;
            nextCounts[pred] = c;
          }
        }
      }

      const curF = forwardLen[p];
      const curOff = p * MAX_STATES;
      let fillSum = 0;
      let emptySum = 0;
      for (let k = 0; k < curF; k++) {
        const state = forwardList[curOff + k];
        const j = (state / stride) | 0;
        const t = state - j * stride;
        const prefix = track ? forwardCounts[curOff + state] : 0;
        if (value !== FILLED) {
          let nx = -1;
          if (t === 0) nx = state;
          else if (j < blocks && t === clue[j]) nx = (j + 1) * stride;
          if (nx >= 0 && (curBits[nx >> 3] & (1 << (nx & 7))) !== 0) {
            canEmptyBits[p >> 3] |= 1 << (p & 7);
            if (track) {
              emptySum += prefix * curCounts[nx];
              if (emptySum > COUNT_CAP * COUNT_CAP) emptySum = COUNT_CAP * COUNT_CAP;
            }
          }
        }
        if (value !== EMPTY && j < blocks) {
          let nx = -1;
          if (t === 0) nx = j * stride + 1;
          else if (t < clue[j]) nx = state + 1;
          if (nx >= 0 && (curBits[nx >> 3] & (1 << (nx & 7))) !== 0) {
            canFillBits[p >> 3] |= 1 << (p & 7);
            if (track) {
              fillSum += prefix * curCounts[nx];
              if (fillSum > COUNT_CAP * COUNT_CAP) fillSum = COUNT_CAP * COUNT_CAP;
            }
          }
        }
      }

      if (track) {
        const weightOff = id * MAX_N + p;
        fillWeight[weightOff] = fillSum;
        emptyWeight[weightOff] = emptySum;
      }

      curBits.fill(0);
      let tmpBits = curBits;
      curBits = nextBits;
      nextBits = tmpBits;
      let tmpList = curList;
      curList = nextList;
      nextList = tmpList;
      let tmpCounts = curCounts;
      curCounts = nextCounts;
      nextCounts = tmpCounts;
      curLen = nextLen;
    }

    const completable = (curBits[0] & 1) !== 0;
    if (!completable) return -1;

    let changeCount = 0;
    let ambiguous = 0;
    let first = -1;
    for (let p = 0; p < n; p++) {
      const fill = (canFillBits[p >> 3] & (1 << (p & 7))) !== 0;
      const empty = (canEmptyBits[p >> 3] & (1 << (p & 7))) !== 0;
      if (fill && empty) {
        ambiguous++;
        if (first < 0) first = p;
      } else if (fill || empty) {
        const index = id < height ? cellBase + p : p * width + cellBase;
        if (grid[index] === UNKNOWN) {
          changeIndex[changeCount] = index;
          changeValue[changeCount] = fill ? FILLED : EMPTY;
          changeCount++;
        }
      } else {
        return -1;
      }
    }

    if (track) {
      lineAmbiguous[id] = ambiguous;
      lineFirst[id] = first;
    }
    return changeCount;
  }

  function analyzeFast(grid, id, track) {
    stats.analyze++;
    const n = lineLength(id);
    const clue = lineClue(id);
    const blocks = clue.length;
    const base = id * blockStride;
    const cellBase = id < height ? id * width : id - height;

    const pos0 = 0;
    for (let j = 0; j <= blocks; j++) {
      forwardL[pos0 + j] = 0;
      forwardM[pos0 + j] = 0;
      forwardH[pos0 + j] = 0;
    }
    forwardL[0] = 1;

    for (let p = 0; p < n; p++) {
      const index = id < height ? cellBase + p : p * width + cellBase;
      const value = grid[index];
      const curBase = p * blockStride;
      const nextBase = (p + 1) * blockStride;
      for (let j = 0; j <= blocks; j++) {
        forwardL[nextBase + j] = 0;
        forwardM[nextBase + j] = 0;
        forwardH[nextBase + j] = 0;
      }

      for (let j = 0; j <= blocks; j++) {
        const curL = forwardL[curBase + j];
        const curM = forwardM[curBase + j];
        const curH = forwardH[curBase + j];
        if (value !== FILLED) {
          if ((curL & 1) !== 0) forwardL[nextBase + j] |= 1;
          if (j < blocks && (((curL & compL[base + j]) | (curM & compM[base + j]) | (curH & compH[base + j])) !== 0)) {
            forwardL[nextBase + j + 1] |= 1;
          }
        }
        if (value !== EMPTY && j < blocks) {
          const a = curL & maskL[base + j];
          const b = curM & maskM[base + j];
          const c = curH & maskH[base + j];
          forwardL[nextBase + j] |= a << 1;
          forwardM[nextBase + j] |= (b << 1) | (a >>> 31);
          forwardH[nextBase + j] |= (c << 1) | (b >>> 31);
        }
      }
    }

    let curL = backLA;
    let curM = backMA;
    let curH = backHA;
    let nextL = backLB;
    let nextM = backMB;
    let nextH = backHB;
    for (let j = 0; j <= blocks; j++) {
      curL[j] = 0;
      curM[j] = 0;
      curH[j] = 0;
    }
    curL[blocks] = 1;
    if (blocks > 0) {
      const k = base + blocks - 1;
      curL[blocks - 1] |= compL[k];
      curM[blocks - 1] |= compM[k];
      curH[blocks - 1] |= compH[k];
    }

    for (let p = n - 1; p >= 0; p--) {
      const index = id < height ? cellBase + p : p * width + cellBase;
      const value = grid[index];
      for (let j = 0; j <= blocks; j++) {
        nextL[j] = 0;
        nextM[j] = 0;
        nextH[j] = 0;
      }

      if (value !== EMPTY) {
        for (let j = 0; j <= blocks; j++) {
          const l = curL[j];
          const m = curM[j];
          const h = curH[j];
          nextL[j] |= (l >>> 1) | ((m & 1) << 31);
          nextM[j] |= (m >>> 1) | ((h & 1) << 31);
          nextH[j] |= h >>> 1;
        }
      }
      if (value !== FILLED) {
        for (let j = 0; j <= blocks; j++) {
          if ((curL[j] & 1) !== 0) {
            nextL[j] |= 1;
            if (j > 0) {
              const k = base + j - 1;
              nextL[j - 1] |= compL[k];
              nextM[j - 1] |= compM[k];
              nextH[j - 1] |= compH[k];
            }
          }
        }
      }

      const fBase = p * blockStride;
      let fillPossible = false;
      let emptyPossible = false;
      for (let j = 0; j <= blocks; j++) {
        const fL = forwardL[fBase + j];
        const fM = forwardM[fBase + j];
        const fH = forwardH[fBase + j];
        if (value !== EMPTY && j < blocks) {
          const sL = (curL[j] >>> 1) | ((curM[j] & 1) << 31);
          const sM = (curM[j] >>> 1) | ((curH[j] & 1) << 31);
          const sH = curH[j] >>> 1;
          if ((((fL & maskL[base + j]) & sL) | ((fM & maskM[base + j]) & sM) | ((fH & maskH[base + j]) & sH)) !== 0) fillPossible = true;
        }
        if (value !== FILLED) {
          if ((fL & curL[j] & 1) !== 0) emptyPossible = true;
          if (j < blocks && (((fL & compL[base + j]) | (fM & compM[base + j]) | (fH & compH[base + j])) !== 0) && (curL[j + 1] & 1) !== 0) emptyPossible = true;
        }
      }
      canFill[p] = fillPossible ? 1 : 0;
      canEmpty[p] = emptyPossible ? 1 : 0;

      let tL = curL;
      curL = nextL;
      nextL = tL;
      let tM = curM;
      curM = nextM;
      nextM = tM;
      let tH = curH;
      curH = nextH;
      nextH = tH;
    }

    if ((curL[0] & 1) === 0) return -1;

    let changeCount = 0;
    let ambiguous = 0;
    let first = -1;
    for (let p = 0; p < n; p++) {
      const fill = canFill[p] !== 0;
      const empty = canEmpty[p] !== 0;
      if (fill && empty) {
        ambiguous++;
        if (first < 0) first = p;
      } else if (fill || empty) {
        const index = id < height ? cellBase + p : p * width + cellBase;
        if (grid[index] === UNKNOWN) {
          changeIndex[changeCount] = index;
          changeValue[changeCount] = fill ? FILLED : EMPTY;
          changeCount++;
        }
      } else {
        return -1;
      }
    }

    if (track) {
      lineAmbiguous[id] = ambiguous;
      lineFirst[id] = first;
    }
    return changeCount;
  }

  function analyzeNarrow(grid, id, track) {
    stats.analyze++;
    backLB.fill(0);
    const n = lineLength(id);
    const clue = lineClue(id);
    const blocks = clue.length;
    const base = id * blockStride;
    const cellBase = id < height ? id * width : id - height;

    forwardL[0] = 1;
    forwardMin[0] = 0;
    forwardMax[0] = 0;
    let curMin = 0;
    let curMax = 0;

    for (let p = 0; p < n; p++) {
      const index = id < height ? cellBase + p : p * width + cellBase;
      const value = grid[index];
      const curBase = p * blockStride;
      const nextBase = (p + 1) * blockStride;
      const limit = curMax < blocks ? curMax + 1 : blocks;
      for (let j = curMin; j <= limit; j++) forwardL[nextBase + j] = 0;
      let nextMin = blocks + 1;
      let nextMax = -1;

      for (let j = curMin; j <= curMax; j++) {
        const cur = forwardL[curBase + j];
        if (value !== FILLED) {
          if ((cur & 1) !== 0) {
            forwardL[nextBase + j] |= 1;
            if (j < nextMin) nextMin = j;
            if (j > nextMax) nextMax = j;
          }
          if (j < blocks && (cur & compL[base + j]) !== 0) {
            forwardL[nextBase + j + 1] |= 1;
            if (j + 1 < nextMin) nextMin = j + 1;
            if (j + 1 > nextMax) nextMax = j + 1;
          }
        }
        if (value !== EMPTY && j < blocks) {
          const a = cur & maskL[base + j];
          if (a !== 0) {
            forwardL[nextBase + j] |= a << 1;
            if (j < nextMin) nextMin = j;
            if (j > nextMax) nextMax = j;
          }
        }
      }
      if (nextMin > nextMax) return -1;
      forwardMin[p + 1] = nextMin;
      forwardMax[p + 1] = nextMax;
      curMin = nextMin;
      curMax = nextMax;
    }

    for (let j = 0; j <= blocks; j++) backLA[j] = 0;
    backLA[blocks] = 1;
    if (blocks > 0) backLA[blocks - 1] |= compL[base + blocks - 1];
    let backMin = blocks > 0 ? blocks - 1 : blocks;
    let backMax = blocks;
    let cur = backLA;
    let next = backLB;

    for (let p = n - 1; p >= 0; p--) {
      const index = id < height ? cellBase + p : p * width + cellBase;
      const value = grid[index];
      const predMin = backMin > 0 ? backMin - 1 : 0;
      const predMax = backMax;
      for (let j = predMin; j <= predMax; j++) next[j] = 0;
      let actualMin = blocks + 1;
      let actualMax = -1;

      if (value !== EMPTY) {
        for (let j = backMin; j <= backMax; j++) {
          const shifted = cur[j] >>> 1;
          if (shifted !== 0) {
            next[j] |= shifted;
            if (j < actualMin) actualMin = j;
            if (j > actualMax) actualMax = j;
          }
        }
      }
      if (value !== FILLED) {
        for (let j = backMin; j <= backMax; j++) {
          if ((cur[j] & 1) !== 0) {
            next[j] |= 1;
            if (j < actualMin) actualMin = j;
            if (j > actualMax) actualMax = j;
            if (j > 0) {
              next[j - 1] |= compL[base + j - 1];
              if (j - 1 < actualMin) actualMin = j - 1;
              if (j - 1 > actualMax) actualMax = j - 1;
            }
          }
        }
      }

      let fillPossible = false;
      let emptyPossible = false;
      const fBase = p * blockStride;
      for (let j = forwardMin[p]; j <= forwardMax[p]; j++) {
        const f = forwardL[fBase + j];
        if (value !== EMPTY && j < blocks && ((f & maskL[base + j]) & (cur[j] >>> 1)) !== 0) fillPossible = true;
        if (value !== FILLED) {
          if ((f & cur[j] & 1) !== 0) emptyPossible = true;
          if (j < blocks && (f & compL[base + j]) !== 0 && (cur[j + 1] & 1) !== 0) emptyPossible = true;
        }
      }
      canFill[p] = fillPossible ? 1 : 0;
      canEmpty[p] = emptyPossible ? 1 : 0;

      const tmp = cur;
      cur = next;
      next = tmp;
      backMin = actualMin;
      backMax = actualMax;
      if (backMin > backMax) return -1;
    }

    if ((cur[0] & 1) === 0) return -1;

    let changeCount = 0;
    let ambiguous = 0;
    let first = -1;
    for (let p = 0; p < n; p++) {
      const fill = canFill[p] !== 0;
      const empty = canEmpty[p] !== 0;
      if (fill && empty) {
        ambiguous++;
        if (first < 0) first = p;
      } else if (fill || empty) {
        const index = id < height ? cellBase + p : p * width + cellBase;
        if (grid[index] === UNKNOWN) {
          changeIndex[changeCount] = index;
          changeValue[changeCount] = fill ? FILLED : EMPTY;
          changeCount++;
        }
      } else {
        return -1;
      }
    }

    if (track) {
      lineAmbiguous[id] = ambiguous;
      lineFirst[id] = first;
    }
    return changeCount;
  }

  function propagate(grid, seedCount, track) {
    stats.propagate++;
    let head = 0;
    let tail = 0;
    if (seedCount < 0) {
      for (let id = 0; id < lineCount; id++) {
        inQueue[id] = 1;
        queue[tail++] = id;
      }
    } else {
      for (let k = 0; k < seedCount; k++) {
        const id = seedBuffer[k];
        if (inQueue[id] === 0) {
          inQueue[id] = 1;
          queue[tail++] = id;
        }
      }
    }

    while (head < tail) {
      if (stats.analyze >= WORK_BUDGET) {
        budgetExceeded = true;
        while (head < tail) inQueue[queue[head++]] = 0;
        return false;
      }
      const id = queue[head++];
      inQueue[id] = 0;
      const count = lineWide[id] === 0 ? analyzeNarrow(grid, id, track) : analyzeFast(grid, id, track);
      if (count < 0) {
        while (head < tail) inQueue[queue[head++]] = 0;
        return false;
      }
      for (let k = 0; k < count; k++) {
        const index = changeIndex[k];
        grid[index] = changeValue[k];
        let perpendicular;
        let row;
        if (id < height) {
          row = id;
          perpendicular = height + (index - id * width);
        }
        else {
          const x = id - height;
          row = (index - x) / width;
          perpendicular = (index - x) / width;
        }
        if (track) {
          lineVersion[row]++;
          lineVersion[height + (index - row * width)]++;
        }
        if (inQueue[perpendicular] === 0) {
          inQueue[perpendicular] = 1;
          queue[tail++] = perpendicular;
        }
      }
    }
    return true;
  }

  function isSolved(grid) {
    for (let i = 0; i < size; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  function countLine(id, grid) {
    const n = lineLength(id);
    const clue = lineClue(id);
    const blocks = clue.length;
    const cellBase = id < height ? id * width : id - height;
    countMemo.fill(-1);

    const rec = (j, pos) => {
      if (j === blocks) {
        for (let p = pos; p < n; p++) {
          const index = id < height ? cellBase + p : p * width + cellBase;
          if (grid[index] === FILLED) return 0;
        }
        return 1;
      }
      if (pos >= n) return 0;
      const key = j * (MAX_N + 1) + pos;
      const old = countMemo[key];
      if (old >= 0) return old;
      let total = 0;
      let index = id < height ? cellBase + pos : pos * width + cellBase;
      if (grid[index] !== FILLED) total += rec(j, pos + 1);
      const length = clue[j];
      if (pos + length <= n) {
        let fits = true;
        for (let p = pos; p < pos + length; p++) {
          index = id < height ? cellBase + p : p * width + cellBase;
          if (grid[index] === EMPTY) {
            fits = false;
            break;
          }
        }
        if (fits) {
          if (pos + length === n) total += rec(j + 1, n);
          else {
            index = id < height ? cellBase + pos + length : (pos + length) * width + cellBase;
            if (grid[index] !== FILLED) total += rec(j + 1, pos + length + 1);
          }
        }
      }
      if (total > COUNT_CAP) total = COUNT_CAP;
      countMemo[key] = total;
      return total;
    };
    return rec(0, 0);
  }

  function probe(grid) {
    testedRow.fill(-1);
    testedCol.fill(-1);
    for (;;) {
      stats.probeRounds++;
      const order = [];
      for (let id = 0; id < lineCount; id++) {
        const n = lineLength(id);
        let hasUnknown = false;
        for (let p = 0; p < n; p++) {
          const index = lineCell(id, p);
          if (grid[index] === UNKNOWN) {
            hasUnknown = true;
            break;
          }
        }
        if (hasUnknown) {
          lineCounts[id] = countLine(id, grid);
          order.push(id);
        }
      }
      order.sort((a, b) => lineCounts[a] - lineCounts[b] || a - b);
      eligible.fill(0);
      const take = order.length < 24 ? order.length : 24;
      for (let k = 0; k < take; k++) {
        const id = order[k];
        const n = lineLength(id);
        for (let p = 0; p < n; p++) {
          const index = lineCell(id, p);
          if (grid[index] === UNKNOWN) eligible[index] = 1;
        }
      }
      let forcedCount = 0;
      for (let index = 0; index < size; index++) {
        if (grid[index] !== UNKNOWN || eligible[index] === 0) continue;
        const y = (index / width) | 0;
        const x = index - y * width;
        if (testedRow[index] === lineVersion[y] && testedCol[index] === lineVersion[height + x]) continue;
        testedRow[index] = lineVersion[y];
        testedCol[index] = lineVersion[height + x];
        seedBuffer[0] = y;
        seedBuffer[1] = height + x;

        probeFilled.set(grid);
        probeFilled[index] = FILLED;
        stats.probeTests++;
        if (!propagate(probeFilled, 2, false)) {
          forcedIndex[forcedCount] = index;
          forcedValue[forcedCount++] = EMPTY;
          continue;
        }

        probeEmpty.set(grid);
        probeEmpty[index] = EMPTY;
        if (!propagate(probeEmpty, 2, false)) {
          forcedIndex[forcedCount] = index;
          forcedValue[forcedCount++] = FILLED;
        }
      }

      if (forcedCount === 0) return true;
      stats.forced += forcedCount;

      let seedCount = 0;
      for (let k = 0; k < forcedCount; k++) {
        const index = forcedIndex[k];
        grid[index] = forcedValue[k];
        const y = (index / width) | 0;
        const x = index - y * width;
        lineVersion[y]++;
        lineVersion[height + x]++;
        seedBuffer[seedCount++] = y;
        seedBuffer[seedCount++] = height + x;
      }
      if (!propagate(grid, seedCount, true)) return false;
    }
  }

  function choose(grid) {
    let bestId = -1;
    let best = 0x7fffffff;
    for (let id = 0; id < lineCount; id++) {
      const value = lineAmbiguous[id];
      if (value > 0 && value < best) {
        best = value;
        bestId = id;
      }
    }
    if (bestId < 0) return -1;
    const p = lineFirst[bestId];
    const index = lineCell(bestId, p);
    choiceFirst[index] = FILLED;
    choiceSecond[index] = EMPTY;
    return index;
  }

  function dfs(grid) {
    stats.dfs++;
    if (budgetExceeded) return false;
    if (!propagate(grid, -1, true)) return false;
    if (isSolved(grid)) return true;

    if (!probe(grid)) return false;
    if (budgetExceeded) return false;
    if (isSolved(grid)) return true;

    if (!propagate(grid, -1, true)) return false;
    if (budgetExceeded) return false;
    if (isSolved(grid)) return true;

    const index = choose(grid);
    if (index < 0) return false;
    const first = choiceFirst[index];
    const second = choiceSecond[index];

    const branch = grid.slice();
    branch[index] = first;
    if (dfs(branch)) {
      grid.set(branch);
      return true;
    }
    if (budgetExceeded) return false;
    branch.set(grid);
    branch[index] = second;
    if (dfs(branch)) {
      grid.set(branch);
      return true;
    }
    return false;
  }

  function solve() {
    const grid = new Int8Array(size);
    const ok = dfs(grid);
    return { grid, ok, budgetExceeded };
  }

  function verifies(grid) {
    for (let y = 0; y < height; y++) {
      const cells = [];
      for (let x = 0; x < width; x++) cells.push(grid[y * width + x]);
      if (!sameClue(clueOf(cells), rows[y])) return false;
    }
    for (let x = 0; x < width; x++) {
      const cells = [];
      for (let y = 0; y < height; y++) cells.push(grid[y * width + x]);
      if (!sameClue(clueOf(cells), cols[x])) return false;
    }
    return true;
  }

  return { solve, verifies, propagate, analyze: analyzeFast, analyzeNarrow, analyzeFast, choose, probe, isSolved, stats, changeIndex, changeValue, canFill, canEmpty, lineAmbiguous, lineFirst, budgetExceeded };
}

function readPuzzle(text) {
  const lines = text.trim().split('\n').map((line) => line.replace(/\r$/, ''));
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(parseClue(lines[1 + y] ?? ''));
  for (let x = 0; x < width; x++) cols.push(parseClue(lines[1 + height + x] ?? ''));
  return { width, height, rows, cols };
}

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(input).sort()) {
  const puzzle = readPuzzle(readFileSync(join(input, id, 'puzzle.txt'), 'utf8'));
  const solver = createSolver(puzzle.width, puzzle.height, puzzle.rows, puzzle.cols);
  const { grid } = solver.solve();
  const answer = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    answer.push(row);
  }
  mkdirSync(join(output, id), { recursive: true });
  writeFileSync(join(output, id, 'solution.txt'), answer.join('\n') + '\n');
}
