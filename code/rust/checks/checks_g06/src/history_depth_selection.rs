//! Finite computation: selection burden over a record-reading law class, the second (host)
//! readout, and the history-depth census on a two-point setting.
//!
//! What is computed, and on which objects.
//! - Setting A: three data {0,1,2} and three operations given by value tables (1,2,0),
//!   (0,0,0), (1,2,2). A RECORD LAW is a table over the 9 cells (previous, active): each cell
//!   holds "no operation" or one of the 3 operations, so there are 4^9 = 262144 laws. A run
//!   from a start datum keeps a tape; at each step the law is read at the cell (entry before
//!   the last on the tape, active datum), the start being its own predecessor; no operation
//!   halts the run; the run stops after the fuel (8 firings).
//! - SEEN RUN: the tape [0, 1, 2, 0] read from start 0 at scale 3. SURVIVORS are the laws
//!   whose own run replays it. The declared inputs are the pool of pairs (start in 0..2,
//!   scale in 1..8): 24 inputs; the readout of an input is the tape prefix of length
//!   scale + 1 of the run from that start. The residual classes are the classes of the
//!   partition of the survivors by all 24 inputs.
//! - SELECTION BURDEN (task, comparison class, cost measure). Task: choose declared inputs so
//!   that the partition of the survivors by those inputs has as many classes as the partition
//!   by the whole pool (it is not a task of singling out one law; the residual classes are
//!   not singletons). Comparison class: subsets of the 24-input pool. Cost measure: the
//!   number of inputs in the subset. The minimum over that class is found by examining every
//!   subset of size 0, 1, 2 and 3 (path A, over one representative per residual class) and,
//!   independently, every subset of size at most 2 over all survivors (path B), together
//!   with a size-3 witness re-verified by re-running every survivor.
//! - SECOND READOUT: the run reported with the index of the operation fired beside each
//!   entry. This is a HOST READOUT (the interpreter reports the index; the process does not
//!   write it). It is computed twice: as the partition by annotated runs (path A) and as the
//!   tape partition refined by the cell values at the cells a run reads (path B); the number
//!   of disagreements between the two partitions is reported.
//! - MEMORYLESS COMPARISON: the 4^3 = 64 laws that read the active datum only, the 8
//!   survivors of the same seen run, and the number of residual classes (1).
//! - Setting B (depth census): two data, operations (1,0) and (0,1), fuel 6. Depth 0 reads
//!   the active datum, depth 1 the pair (previous, active), depth 2 the triple; a short tape
//!   is padded on the left with its first entry. All programs (each key holds no operation
//!   or one operation) are run from both starts, 3^2 + 3^4 + 3^8 = 6651 programs. Reported:
//!   tapes realised per depth, tapes that break the ceiling "functional in d entries" of the
//!   depth below, tapes the lower depth does not realise, and the short halting runs among
//!   them.
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
//! research/record_reading/selection.py, research/record_reading/depth.py,
//! research/record_reading/evidence/record.json, research/record_reading/tests/test_depth.py.
//! The code here is written anew from what those files compute.
//!
//! Bound: setting A with all 262144 record laws enumerated (none sampled), starts 0..2,
//! scales 1..8, fuel 8, subsets of the 24-input pool of size at most 3; setting B with 2
//! data, 2 operations, fuel 6, depths 0, 1, 2. The survivor count is also cross-checked
//! against a factorised count (cells fixed by the seen run times free cells).
//!
//! Cost measure: laws and programs enumerated, 262144 + 64 + 6651 = 268859 (reported as
//! `cost`). It is not a bound on work: runs, partitions and the 2325 subsets examined in
//! path A (reported as `subsets_examined_path_a`) come on top.
//!
//! A pass shows: at the stated bound, the recomputed counts equal EXPECTED; no subset of
//! size 1 or 2 of the declared pool separates the survivors as finely as the pool, a subset
//! of size 3 does and is re-verified by re-running every survivor; the fixed negative cases
//! are refused.
//!
//! A pass does not show: anything beyond the stated setting, class, pool, fuel and depths;
//! a minimum over other input pools, settings, readouts or fuels; that depth d+1 realises
//! more than depth d at larger carriers or for depths above 2; nor does it make the second
//! readout a field the process writes. The counts instantiate no Omega Lean theorem.
//!
//! AuthorityEffect: None; finite integer check. Arithmetic is integers only.

use crate::jobj;
use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::Write;

pub const LABEL: &str = "FINITE_COMPUTATION";

// ---- setting A ----
pub const OPS_A: [[u8; 3]; 3] = [[1, 2, 0], [0, 0, 0], [1, 2, 2]];
pub const N_A: usize = 3;
pub const FUEL_A: usize = 8;
pub const STARTS: [u8; 3] = [0, 1, 2];
pub const SEEN: [u8; 4] = [0, 1, 2, 0]; // start 0, scale 3
pub const NONE: i8 = -1;

// ---- setting B ----
pub const OPS_B: [[u8; 2]; 2] = [[1, 0], [0, 1]];
pub const N_B: usize = 2;
pub const FUEL_B: usize = 6;

pub const BOUND: &str = "4^9=262144 record laws on 3 data, 3 operations, fuel 8, pool of 24 inputs (starts 0..2 x scales 1..8), subsets of size <= 3; ladder on 2 data, 2 operations, fuel 6, depths 0..2";

pub const EXPECTED: [(&str, i64); 35] = [
    ("record_laws", 262144),
    ("record_survivors", 32768),
    ("record_survivors_factorised", 32768),
    ("residual_classes", 45),
    ("largest_residual_class", 4096),
    ("class_of_seen_law", 4096),
    ("min_burden_record", 3),
    ("subsets_succeeding_size_0", 0),
    ("subsets_succeeding_size_1", 0),
    ("subsets_succeeding_size_2", 0),
    ("subsets_succeeding_size_3", 280),
    ("legacy_witness_succeeds", 1),
    ("host_readout_classes", 896),
    ("host_readout_largest_class", 64),
    ("host_readout_path_disagreements", 0),
    ("memoryless_laws", 64),
    ("memoryless_survivors", 8),
    ("memoryless_classes", 1),
    ("memoryless_host_readout_classes", 8),
    ("memoryless_min_burden", 0),
    ("pathAB_subset_disagreements", 0),
    ("depth0_tapes", 10),
    ("depth1_tapes", 22),
    ("depth2_tapes", 70),
    ("depth1_breaking_lower_ceiling", 8),
    ("depth2_breaking_lower_ceiling", 38),
    ("depth1_not_realised_by_lower", 12),
    ("depth2_not_realised_by_lower", 48),
    ("depth1_short_halting_extras", 4),
    ("depth2_short_halting_extras", 10),
    ("ceiling_violations", 0),
    ("breaking_realised_below", 0),
    ("functional_criteria_disagreements", 0),
    ("negative_refusals", 4),
    ("cost", 268859),
];

/// A record law: 9 cells, index prev*3+x, each NONE or an operation index.
pub type Law = [i8; 9];
pub type Tape = Vec<u8>;
/// The runs at fuel 8 from the three starts.
pub type Signature = [Tape; 3];
/// A declared input (start, scale).
pub type Input = (u8, usize);

/// The pool of declared inputs: starts 0..2 times scales 1..8, in that order.
pub fn pool() -> Vec<Input> {
    STARTS.iter().flat_map(|&s| (1..=8).map(move |c| (s, c))).collect()
}

// ------------------------------------------------------------------ setting A

/// Tape of a record law and the operation index fired at each step, after at most `steps`
/// firings. The fired indices are the HOST READOUT: the interpreter reports them; the
/// process writes only the tape.
pub fn run_annotated(law: &Law, start: u8, steps: usize) -> (Tape, Vec<u8>) {
    let mut tape = vec![start];
    let mut fired = Vec::new();
    let mut x = start;
    for _ in 0..steps {
        let prev = if tape.len() >= 2 { tape[tape.len() - 2] } else { x };
        let k = law[prev as usize * N_A + x as usize];
        if k == NONE {
            break;
        }
        x = OPS_A[k as usize][x as usize];
        tape.push(x);
        fired.push(k as u8);
    }
    (tape, fired)
}

/// Tape of a record law after at most `steps` firings.
pub fn run_law(law: &Law, start: u8, steps: usize) -> Tape {
    let mut tape = vec![start];
    let mut x = start;
    for _ in 0..steps {
        let prev = if tape.len() >= 2 { tape[tape.len() - 2] } else { x };
        let k = law[prev as usize * N_A + x as usize];
        if k == NONE {
            break;
        }
        x = OPS_A[k as usize][x as usize];
        tape.push(x);
    }
    tape
}

/// The replay check: the law's own run from start 0 at scale 3 reads the seen tape.
pub fn replays(law: &Law) -> bool {
    run_law(law, 0, 3) == SEEN
}

/// All 4^9 record laws.
pub fn all_laws() -> Vec<Law> {
    let mut out = Vec::with_capacity(262144);
    for code in 0u32..(1 << 18) {
        let mut law = [NONE; 9];
        for (cell, slot) in law.iter_mut().enumerate() {
            *slot = ((code >> (2 * (8 - cell))) & 3) as i8 - 1;
        }
        out.push(law);
    }
    out
}

/// The 4^3 laws that read the active datum only.
pub fn memoryless_laws() -> Vec<Law> {
    let mut out = Vec::new();
    for code in 0u32..64 {
        let m: Vec<i8> = (0..3).map(|x| ((code >> (2 * (2 - x))) & 3) as i8 - 1).collect();
        let mut law = [NONE; 9];
        for p in 0..3 {
            for x in 0..3 {
                law[p * 3 + x] = m[x];
            }
        }
        out.push(law);
    }
    out
}

pub fn survivors_of(laws: &[Law]) -> Vec<Law> {
    laws.iter().filter(|law| replays(law)).copied().collect()
}

/// Cells read by the seen run each admit the operations carrying the datum on; the other
/// cells are free. Valid because the three cells read are distinct (an error otherwise).
pub fn factorised_survivor_count() -> Result<u64, String> {
    let mut cells = Vec::new();
    let mut count = 1u64;
    let tape = SEEN;
    for i in 0..tape.len() - 1 {
        let prev = if i >= 1 { tape[i - 1] } else { tape[i] };
        cells.push((prev, tape[i]));
        count *= OPS_A.iter().filter(|op| op[tape[i] as usize] == tape[i + 1]).count() as u64;
    }
    if cells.iter().collect::<BTreeSet<_>>().len() != cells.len() {
        return Err("cells read by the seen run repeat: factorisation not valid".into());
    }
    Ok(count * 4u64.pow((N_A * N_A - cells.len()) as u32))
}

pub fn signature(law: &Law) -> Signature {
    [run_law(law, 0, 8), run_law(law, 1, 8), run_law(law, 2, 8)]
}

/// The tape prefix of length scale + 1 (the whole tape when it is shorter).
pub fn readout(sig: &Signature, inp: Input) -> &[u8] {
    let tape = &sig[inp.0 as usize];
    &tape[..tape.len().min(inp.1 + 1)]
}

fn readouts<'a>(sig: &'a Signature, inputs: &[Input]) -> Vec<&'a [u8]> {
    inputs.iter().map(|&i| readout(sig, i)).collect()
}

/// Number of classes of the partition by the given inputs, and the class sizes by key.
pub fn partition_count_and_sizes<'a>(sigs: &'a [Signature], inputs: &[Input]) -> (usize, BTreeMap<Vec<&'a [u8]>, usize>) {
    let mut keys: BTreeMap<Vec<&[u8]>, usize> = BTreeMap::new();
    for sg in sigs {
        *keys.entry(readouts(sg, inputs)).or_insert(0) += 1;
    }
    (keys.len(), keys)
}

/// Per pool input, a small integer id of the readout of each survivor.
pub fn input_ids(sigs: &[Signature]) -> Vec<Vec<u32>> {
    pool()
        .into_iter()
        .map(|inp| {
            let mut table: BTreeMap<&[u8], u32> = BTreeMap::new();
            sigs.iter()
                .map(|sg| {
                    let next = table.len() as u32;
                    *table.entry(readout(sg, inp)).or_insert(next)
                })
                .collect()
        })
        .collect()
}

/// The k-subsets of 0..n as increasing index lists, in lexicographic order.
pub fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, k: usize, from: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in from..n {
            cur.push(i);
            go(n, k, i + 1, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    go(n, k, 0, &mut Vec::new(), &mut out);
    out
}

pub struct PathA {
    /// Number of succeeding subsets of size 0, 1, 2, 3.
    pub succ: [u64; 4],
    pub examined: u64,
    /// Class count per subset (pool indices).
    pub counts: BTreeMap<Vec<usize>, usize>,
    /// The first succeeding subset in enumeration order.
    pub first: Option<Vec<Input>>,
}

/// Every subset of size 0..3 of the pool, evaluated over one representative per residual class.
pub fn min_burden_path_a(sigs: &[Signature], target: usize) -> PathA {
    let pool = pool();
    let mut seen: BTreeSet<Vec<&[u8]>> = BTreeSet::new();
    let mut reps: Vec<&Signature> = Vec::new();
    for sg in sigs {
        if seen.insert(readouts(sg, &pool)) {
            reps.push(sg);
        }
    }
    let mut out = PathA { succ: [0; 4], examined: 0, counts: BTreeMap::new(), first: None };
    for size in 0..4 {
        for sub in combinations(pool.len(), size) {
            out.examined += 1;
            let inputs: Vec<Input> = sub.iter().map(|&i| pool[i]).collect();
            let c = reps.iter().map(|sg| readouts(sg, &inputs)).collect::<BTreeSet<_>>().len();
            if c == target {
                out.succ[size] += 1;
                if out.first.is_none() {
                    out.first = Some(inputs);
                }
            }
            out.counts.insert(sub, c);
        }
    }
    out
}

/// Every subset of size <= 2 over ALL survivors (integer ids), no representatives.
pub fn min_burden_path_b(ids: &[Vec<u32>]) -> BTreeMap<Vec<usize>, usize> {
    let mut counts = BTreeMap::new();
    for size in 0..3 {
        for sub in combinations(ids.len(), size) {
            let c = match sub.as_slice() {
                [] => 1,
                [a] => ids[*a].iter().collect::<HashSet<_>>().len(),
                [a, b] => ids[*a].iter().zip(&ids[*b]).map(|(&x, &y)| ((x as u64) << 32) | y as u64).collect::<HashSet<u64>>().len(),
                _ => unreachable!("sizes 0..=2 only"),
            };
            counts.insert(sub, c);
        }
    }
    counts
}

/// Independent witness check: rerun every survivor at each chosen (start, scale) instead of
/// reading prefixes of stored finest runs.
pub fn verify_separation_by_rerunning(survivor_laws: &[Law], inputs: &[Input], target: usize) -> bool {
    let keys: BTreeSet<Vec<Tape>> = survivor_laws.iter().map(|law| inputs.iter().map(|&(s, c)| run_law(law, s, c)).collect()).collect();
    keys.len() == target
}

/// The cells (previous, active) at which the runs read the law: every entry that is not the
/// last one of a run that used all 8 firings.
pub fn reached_cells(tapes: &Signature) -> Vec<(u8, u8)> {
    let mut out = BTreeSet::new();
    for tape in tapes {
        for i in 0..tape.len() {
            if i + 1 < tape.len() || tape.len() - 1 < 8 {
                out.insert((if i >= 1 { tape[i - 1] } else { tape[i] }, tape[i]));
            }
        }
    }
    out.into_iter().collect()
}

pub type Partition = BTreeSet<Vec<usize>>;

/// (partition by annotated runs, partition by tapes refined by cell values at the cells the
/// runs read), each as a set of classes of survivor indices.
pub fn host_readout_partitions(survivor_laws: &[Law]) -> (Partition, Partition) {
    let mut a: BTreeMap<Vec<(Tape, Vec<u8>)>, Vec<usize>> = BTreeMap::new();
    for (idx, law) in survivor_laws.iter().enumerate() {
        let ann: Vec<(Tape, Vec<u8>)> = STARTS.iter().map(|&s| run_annotated(law, s, 8)).collect();
        a.entry(ann).or_default().push(idx);
    }
    let mut tape_classes: BTreeMap<Signature, Vec<usize>> = BTreeMap::new();
    for (idx, law) in survivor_laws.iter().enumerate() {
        tape_classes.entry(signature(law)).or_default().push(idx);
    }
    let mut b: BTreeMap<(Signature, Vec<i8>), Vec<usize>> = BTreeMap::new();
    for (tapes, members) in tape_classes {
        let cells = reached_cells(&tapes);
        for idx in members {
            let law = &survivor_laws[idx];
            let values: Vec<i8> = cells.iter().map(|&(p, x)| law[p as usize * N_A + x as usize]).collect();
            b.entry((tapes.clone(), values)).or_default().push(idx);
        }
    }
    (a.into_values().collect(), b.into_values().collect())
}

// ------------------------------------------------------------------ setting B

/// `table[key]` holds the operation for the window whose entries, read as binary digits, give
/// `key` (window length depth + 1). Short tapes are padded on the left with their first entry.
pub fn run_depth_program(table: &[Option<u8>], depth: usize, start: u8, fuel: usize) -> Tape {
    let mut tape = vec![start];
    for _ in 0..fuel {
        let mut key = 0usize;
        for pos in 0..=depth {
            // position pos of the last depth+1 entries of (depth copies of tape[0]) ++ tape
            let from_end = depth - pos;
            let entry = if from_end < tape.len() { tape[tape.len() - 1 - from_end] } else { tape[0] };
            key = key * N_B + entry as usize;
        }
        match table[key] {
            None => break,
            Some(k) => tape.push(OPS_B[k as usize][*tape.last().expect("tape is not empty") as usize]),
        }
    }
    tape
}

/// The tapes realised at a depth by all programs from both starts, and the number of programs.
pub fn realised_tapes(depth: usize) -> (BTreeSet<Tape>, u64) {
    let keys = N_B.pow(depth as u32 + 1);
    let mut tapes = BTreeSet::new();
    let mut programs = 0u64;
    for code in 0..3u32.pow(keys as u32) {
        let mut rest = code;
        let table: Vec<Option<u8>> = (0..keys)
            .map(|_| {
                let v = rest % 3;
                rest /= 3;
                if v == 0 {
                    None
                } else {
                    Some(v as u8 - 1)
                }
            })
            .collect();
        programs += 1;
        for s in 0..N_B as u8 {
            tapes.insert(run_depth_program(&table, depth, s, FUEL_B));
        }
    }
    (tapes, programs)
}

/// Functional in k entries: equal k-windows have equal successors (dictionary form).
pub fn functional_dict(k: usize, tape: &[u8]) -> bool {
    let mut seen: BTreeMap<&[u8], u8> = BTreeMap::new();
    for i in 0..tape.len().saturating_sub(k) {
        if *seen.entry(&tape[i..i + k]).or_insert(tape[i + k]) != tape[i + k] {
            return false;
        }
    }
    true
}

/// Same criterion stated on pairs of positions (no dictionary).
pub fn functional_pairwise(k: usize, tape: &[u8]) -> bool {
    let last = tape.len().saturating_sub(k);
    for i in 0..last {
        for j in i + 1..last {
            if tape[i..i + k] == tape[j..j + k] && tape[i + k] != tape[j + k] {
                return false;
            }
        }
    }
    true
}

// ------------------------------------------------------------------ checks

fn inputs_json(inputs: &[Input]) -> J {
    J::Arr(inputs.iter().map(|&(s, c)| J::Arr(vec![J::from(s), J::from(c)])).collect())
}

/// Recomputes every count and compares with `expected` (name, value) in the given order.
/// `ok` is: no mismatch, and the size-3 witness found was re-verified by re-running.
pub fn run_checks(expected: &[(&str, i64)]) -> Result<J, String> {
    let pool = pool();
    let mut res = jobj! {};
    // --- selection, record class
    let laws = all_laws();
    res.set("record_laws", J::from(laws.len()));
    let surv = survivors_of(&laws);
    res.set("record_survivors", J::from(surv.len()));
    res.set("record_survivors_factorised", J::from(factorised_survivor_count()?));
    let sigs: Vec<Signature> = surv.iter().map(signature).collect();
    let (target, sizes) = partition_count_and_sizes(&sigs, &pool);
    res.set("residual_classes", J::from(target));
    res.set("largest_residual_class", J::from(*sizes.values().max().ok_or("no survivors")?));
    let forever: Law = [0; 9];
    let forever_sig = signature(&forever);
    let seen_class = sizes.get(&readouts(&forever_sig, &pool)).ok_or("the seen law is in no residual class")?;
    res.set("class_of_seen_law", J::from(*seen_class));

    let path_a = min_burden_path_a(&sigs, target);
    for size in 0..4 {
        res.set(&format!("subsets_succeeding_size_{size}"), J::from(path_a.succ[size]));
    }
    res.set("min_burden_record", J::from((0..4usize).find(|&s| path_a.succ[s] > 0)));
    let legacy_witness: [Input; 3] = [(0, 4), (1, 2), (2, 1)];
    res.set("legacy_witness_succeeds", J::from(verify_separation_by_rerunning(&surv, &legacy_witness, target) as u8));
    // an empty first subset counts as no witness
    let first = path_a.first.as_deref().filter(|f| !f.is_empty());
    res.set("witness_found", first.map(inputs_json).unwrap_or(J::Null));
    let witness_reverified = first.is_some_and(|f| verify_separation_by_rerunning(&surv, f, target));
    res.set("witness_reverified", J::from(witness_reverified));
    res.set("subsets_examined_path_a", J::from(path_a.examined));

    let ids = input_ids(&sigs);
    let counts_b = min_burden_path_b(&ids);
    res.set("pathAB_subset_disagreements", J::from(counts_b.iter().filter(|(s, c)| path_a.counts[*s] != **c).count()));

    // --- host readout
    let (a, b) = host_readout_partitions(&surv);
    res.set("host_readout_classes", J::from(a.len()));
    res.set("host_readout_largest_class", J::from(a.iter().map(Vec::len).max().ok_or("no host readout class")?));
    res.set("host_readout_path_disagreements", J::from(a.symmetric_difference(&b).count()));
    res.set("host_readout_note", J::s("HOST READOUT: the fired index is reported by the interpreter, not written by the process"));

    // --- memoryless comparison
    let mlaws = memoryless_laws();
    let msurv = survivors_of(&mlaws);
    let msigs: Vec<Signature> = msurv.iter().map(signature).collect();
    let (mtarget, _) = partition_count_and_sizes(&msigs, &pool);
    let (ma, _mb) = host_readout_partitions(&msurv);
    let mpath = min_burden_path_a(&msigs, mtarget);
    res.set("memoryless_laws", J::from(mlaws.iter().collect::<BTreeSet<_>>().len()));
    res.set("memoryless_survivors", J::from(msurv.len()));
    res.set("memoryless_classes", J::from(mtarget));
    res.set("memoryless_host_readout_classes", J::from(ma.len()));
    res.set("memoryless_min_burden", J::from((0..4usize).find(|&s| mpath.succ[s] > 0).ok_or("no memoryless subset of size <= 3 succeeds")?));

    // --- depth census
    let mut realised: Vec<BTreeSet<Tape>> = Vec::new();
    let mut programs: Vec<u64> = Vec::new();
    for d in 0..3 {
        let (t, p) = realised_tapes(d);
        realised.push(t);
        programs.push(p);
    }
    for d in 0..3 {
        res.set(&format!("depth{d}_tapes"), J::from(realised[d].len()));
    }
    let mut violations = 0usize;
    for d in 0..3 {
        violations += realised[d].iter().filter(|t| !functional_dict(d + 1, t)).count();
    }
    res.set("ceiling_violations", J::from(violations));
    let mut breaking_realised_below = 0usize;
    for d in [1usize, 2] {
        let breaking: BTreeSet<&Tape> = realised[d].iter().filter(|t| !functional_dict(d, t)).collect();
        let beyond: BTreeSet<&Tape> = realised[d].difference(&realised[d - 1]).collect();
        res.set(&format!("depth{d}_breaking_lower_ceiling"), J::from(breaking.len()));
        res.set(&format!("depth{d}_not_realised_by_lower"), J::from(beyond.len()));
        let extras: Vec<&Tape> = beyond.difference(&breaking).copied().collect();
        res.set(&format!("depth{d}_short_halting_extras"), J::from(extras.len()));
        breaking_realised_below += breaking.iter().filter(|t| realised[d - 1].contains(**t)).count();
        if !(breaking.is_subset(&beyond) && extras.iter().all(|t| t.len() < FUEL_B + 1 && functional_dict(d, t))) {
            res.set(&format!("depth{d}_extras_note"), J::s("extras are not all short and functional: unexpected"));
        }
    }
    res.set("breaking_realised_below", J::from(breaking_realised_below));
    let mut dis = 0usize;
    for length in 1..FUEL_B + 2 {
        for code in 0u32..(1 << length) {
            let t: Tape = (0..length).map(|i| ((code >> (length - 1 - i)) & 1) as u8).collect();
            for k in [1, 2, 3] {
                if functional_dict(k, &t) != functional_pairwise(k, &t) {
                    dis += 1;
                }
            }
        }
    }
    res.set("functional_criteria_disagreements", J::from(dis));
    res.set("programs_per_depth", J::arr(programs.clone()));

    // --- negative cases (each is an explicit comparison; a missed refusal changes the count)
    let mut refusals = 0;
    let outside: Law = [1; 9]; // fires operation 1 everywhere: reads [0, 0, 0, 0]
    if !replays(&outside) && !surv.contains(&outside) {
        refusals += 1;
    }
    let claimed2: [Input; 2] = [(0, 4), (1, 2)];
    if !verify_separation_by_rerunning(&surv, &claimed2, target) && path_a.succ[2] == 0 {
        refusals += 1;
    }
    let corrupted: [Input; 3] = [(0, 4), (1, 2), (1, 1)];
    if !verify_separation_by_rerunning(&surv, &corrupted, target) {
        refusals += 1;
    }
    let tape: Tape = vec![0, 1, 1, 0];
    if !realised[0].contains(&tape) && !functional_dict(1, &tape) && realised[1].contains(&tape) {
        refusals += 1;
    }
    res.set("negative_refusals", J::from(refusals));
    res.set(
        "negative_instances",
        jobj! {
            "law_outside_survivors" => J::arr(outside.iter().map(|&k| k as i32)),
            "claimed_size2_input_set" => inputs_json(&claimed2),
            "corrupted_size3_witness" => inputs_json(&corrupted),
            "tape_claimed_at_depth0_needing_depth1" => J::arr(tape.clone()),
        },
    );

    res.set("cost", J::from(laws.len() as u64 + mlaws.len() as u64 + programs.iter().sum::<u64>()));
    res.set("label", J::s(LABEL));
    res.set("bound", J::s(BOUND));
    let mut mism: Vec<J> = Vec::new();
    for &(k, v) in expected {
        match res.get(k) {
            Some(got) if *got != J::from(v) => mism.push(jobj! {"count" => k, "expected" => v, "got" => got.clone()}),
            Some(_) => {}
            None => mism.push(jobj! {"count" => k, "expected" => v, "got" => "missing"}),
        }
    }
    let ok = mism.is_empty() && witness_reverified;
    res.set("mismatches", J::Arr(mism));
    res.set("ok", J::from(ok));
    Ok(res)
}

/// Prints the report (one line, keys sorted) and PASS or FAIL; returns the exit code.
pub fn main_with(out: &mut dyn Write) -> i32 {
    match run_checks(&EXPECTED) {
        Ok(result) => {
            let ok = result["ok"] == J::Bool(true);
            let _ = writeln!(out, "{}", result.dumps(None, true));
            let _ = writeln!(out, "{}", if ok { "PASS" } else { "FAIL" });
            if ok {
                0
            } else {
                1
            }
        }
        Err(e) => {
            eprintln!("ValueError: {e}");
            1
        }
    }
}
