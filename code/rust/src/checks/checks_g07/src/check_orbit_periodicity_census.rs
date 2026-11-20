//! Finite computation: eventual periodicity of orbits of self-maps of a finite carrier, as a
//! bounded census (a recorded 192-run setting, and every total function on n points,
//! n = 1..5). Port of `scripts/check_orbit_periodicity_census.py`.
//!
//! What is computed.
//! - Census A (recorded setting). A carrier of 3 data and 3 operations, each a table on the
//!   carrier ([`OPS`]). A deterministic program enables at most one operation at each datum,
//!   so there are (3 + 1)^3 = 64 programs; with each of the 3 starts that is 192 runs. Run
//!   semantics: at a datum with an enabled operation the run fires it (moves to the table
//!   value and appends it to the tape, spending one fuel); at a datum with none the run HALTS;
//!   fuel 12 stops the run after 12 firings. For each run: the preperiod and period of the
//!   datum orbit, their sum checked to be at most 3, and the realised tape checked to repeat
//!   with that period from the preperiod on. The tape check has content only on a run whose
//!   tape is longer than preperiod + period; on a run that halts early it compares no index
//!   and is empty. Both kinds of run are counted and reported.
//! - Census B. Every total function g on {0..n-1} for n = 1..5 and every start: preperiod and
//!   period of the orbit.
//! - Both pairs are computed twice: by first-repeat detection with a visited map, and by a
//!   scan over all (i, k), k >= 1, for the least i and then the least k with
//!   state(i) = state(i + k). The number of disagreements is reported.
//! - Operation order. The three tables are listed in sorted order; the legacy runs use the
//!   index order (1,2,0), (0,0,0), (1,2,2). The census over all 64 programs does not depend on
//!   the labelling. The valid control (1,1,1) is the legacy "forever" program under the sorted
//!   labelling.
//! - Negative cases: a claimed period halved on a named run is refused by the tape-repeat
//!   check; the claimed bound "preperiod + period <= n - 1" is refuted by the n-cycle (task:
//!   find a repetition in the orbit of x under g; class: g the n-cycle, x = 0, every
//!   admissible index pair (i, k) with i, k <= 2n; cost: i + k).
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
//! research/coherent_process_limits/limits.py, research/coherent_process_limits/CLAIMS.md,
//! research/coherent_process_limits/evidence/limits.json,
//! research/represented_execution/control.py,
//! research/represented_execution/evidence/process.json. Written anew from what those compute.
//!
//! Bound: carrier size 3 with 3 operations and fuel 12 (192 runs) for census A; carrier sizes
//! n = 1..5 for census B (16739 runs). Cost measure: runs examined, 192 + 16739 = 16931; this
//! counts examined instances, it is not a bound on the work of the two period computations.
//!
//! A pass shows: at these bounds, every examined run has preperiod + period at most the
//! carrier size, no examined tape fails to repeat with the orbit period (the tape check has
//! content on 104 of the 192 runs of census A and is empty on the 88 that halt early), the two
//! period computations agree, and the bound n is attained (n-cycle for the sum, chain for the
//! preperiod). A pass does not show: any statement for larger carriers, other operation
//! tables, other fuels, or any physical or general claim.
//!
//! Lean counterpart: WitnessedDifference.PrefixThreads (DAG node DER-126), same orbit.
//! Instantiated on the examined runs: orbit_eventually_periodic, cycle_period_sum_ge,
//! cycle_period_sum_eq, cycle_fixture_four (n = 4). The Lean works with any g on Nat that maps
//! [0, n) into itself; here all such g on [0, n) for n <= 5 are enumerated, and in census A
//! the map sends a datum to itself where no operation is enabled.
//!
//! AuthorityEffect: None; finite integer check.

use crate::pyjson::{obj, Style, J};
use std::collections::BTreeMap;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str = "census A: carrier 3, 3 operations, 64 programs x 3 starts = 192 runs at fuel 12; \
census B: all n^n functions on n points, n = 1..5, 16739 runs";
pub const FUEL: usize = 12;
/// Operation tables of the recorded setting (carrier {0,1,2}), from
/// research/represented_execution/evidence/process.json (19L57G1), key
/// control_runs[].setting_json.ops, in sorted order.
pub const OPS: [[usize; 3]; 3] = [[0, 0, 0], [1, 2, 0], [1, 2, 2]];
pub const N_A: usize = 3;

pub const EXPECTED: [(&str, i64); 23] = [
    ("runs_A", 192),
    ("largest_preperiod_A", 2),
    ("largest_period_A", 3),
    ("largest_sum_A", 3),
    ("tape_repeat_failures_A", 0),
    ("tape_checked_runs_A", 104),
    ("tape_empty_runs_A", 88),
    ("sum_exceeds_carrier_A", 0),
    ("disagreements_A", 0),
    ("runs_B_n1", 1),
    ("runs_B_n2", 8),
    ("runs_B_n3", 81),
    ("runs_B_n4", 1024),
    ("runs_B_n5", 15625),
    ("largest_sum_B_n1", 1),
    ("largest_sum_B_n2", 2),
    ("largest_sum_B_n3", 3),
    ("largest_sum_B_n4", 4),
    ("largest_sum_B_n5", 5),
    ("largest_preperiod_B_n5", 4),
    ("largest_period_B_n5", 5),
    ("disagreements_B", 0),
    ("sum_exceeds_carrier_B", 0),
];

/// A program: for each datum the enabled operation, or -1 for none.
pub type Choice = Vec<i8>;
/// A named run: (program, start).
pub type Run = (Choice, usize);

/// x, g(x), ..., `length` entries (the Lean orbit g x 0..length-1).
pub fn orbit_states(g: &[usize], x: usize, length: usize) -> Vec<usize> {
    let mut out = vec![x];
    while out.len() < length {
        out.push(g[out[out.len() - 1]]);
    }
    out
}

/// (preperiod, period) by first repeat, using a map from state to first step.
pub fn period_by_visit_map(g: &[usize], x: usize) -> (usize, usize) {
    let mut first: BTreeMap<usize, usize> = BTreeMap::new();
    let (mut s, mut t) = (x, 0);
    while !first.contains_key(&s) {
        first.insert(s, t);
        s = g[s];
        t += 1;
    }
    (first[&s], t - first[&s])
}

/// (preperiod, period): least i, then least k >= 1, with state(i) = state(i + k). Scans i in
/// 0..=n, k in 1..=n over an explicit state list; no visit map. `None` when no repeat is found
/// (the input is not a self-map of 0..n).
pub fn period_by_scan(g: &[usize], x: usize, n: usize) -> Option<(usize, usize)> {
    let st = orbit_states(g, x, 2 * n + 2);
    (0..=n).flat_map(|i| (1..=n).map(move |k| (i, k))).find(|(i, k)| st[*i] == st[i + k])
}

/// g(x) = ops[choice[x]][x] where an operation is enabled, else x (halt = stay).
pub fn function_table(choice: &[i8], ops: &[[usize; 3]]) -> Vec<usize> {
    choice.iter().enumerate().map(|(x, c)| if *c < 0 { x } else { ops[*c as usize][x] }).collect()
}

/// Run: fire the enabled operation (at most one per datum), append the value; halt where none
/// is enabled; stop after `fuel` firings.
pub fn realised_tape(choice: &[i8], ops: &[[usize; 3]], start: usize, fuel: usize) -> Vec<usize> {
    let mut tape = vec![start];
    let mut x = start;
    for _ in 0..fuel {
        let c = choice[x];
        if c < 0 {
            break;
        }
        x = ops[c as usize][x];
        tape.push(x);
    }
    tape
}

/// tape[j] == tape[j - period] for every index j >= pre + period inside the tape.
pub fn tape_repeats(tape: &[usize], pre: usize, period: usize) -> bool {
    (pre + period..tape.len()).all(|j| tape[j] == tape[j - period])
}

/// All tuples of length `len` over `values`, in lexicographic order.
fn product<T: Copy>(values: &[T], len: usize) -> Vec<Vec<T>> {
    let mut out = vec![Vec::new()];
    for _ in 0..len {
        out = out.into_iter().flat_map(|p| values.iter().map(move |v| [p.clone(), vec![*v]].concat())).collect();
    }
    out
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CensusA {
    pub counts: Vec<(String, i64)>,
    pub named_period2_run: Option<Run>,
    pub named_period3_run: Option<Run>,
}

pub fn census_a() -> CensusA {
    let (ops, n, fuel) = (&OPS, N_A, FUEL);
    let (mut runs, mut maxpre, mut maxper, mut maxsum) = (0, 0, 0, 0);
    let (mut tape_fail, mut over, mut disagree, mut checked, mut empty) = (0, 0, 0, 0, 0);
    let (mut first2, mut first3): (Option<Run>, Option<Run>) = (None, None);
    let labels: Vec<i8> = (-1..ops.len() as i8).collect();
    for choice in product(&labels, n) {
        let g = function_table(&choice, ops);
        for start in 0..n {
            runs += 1;
            let (pre, per) = period_by_visit_map(&g, start);
            if Some((pre, per)) != period_by_scan(&g, start, n) {
                disagree += 1;
            }
            if pre + per > n {
                over += 1;
            }
            let tape = realised_tape(&choice, ops, start, fuel);
            if tape.len() > pre + per {
                checked += 1;
            } else {
                empty += 1;
            }
            if !tape_repeats(&tape, pre, per) {
                tape_fail += 1;
            }
            maxpre = maxpre.max(pre);
            maxper = maxper.max(per);
            maxsum = maxsum.max(pre + per);
            if per == 2 && first2.is_none() {
                first2 = Some((choice.clone(), start));
            }
            if per == 3 && first3.is_none() {
                first3 = Some((choice.clone(), start));
            }
        }
    }
    let counts = [
        ("runs_A", runs),
        ("largest_preperiod_A", maxpre as i64),
        ("largest_period_A", maxper as i64),
        ("largest_sum_A", maxsum as i64),
        ("tape_repeat_failures_A", tape_fail),
        ("sum_exceeds_carrier_A", over),
        ("disagreements_A", disagree),
        ("tape_checked_runs_A", checked),
        ("tape_empty_runs_A", empty),
    ];
    CensusA { counts: counts.iter().map(|(k, v)| (k.to_string(), *v)).collect(), named_period2_run: first2, named_period3_run: first3 }
}

pub fn census_b(max_n: usize) -> Vec<(String, i64)> {
    let (mut disagreements, mut exceeds) = (0, 0);
    let mut out = Vec::new();
    for n in 1..=max_n {
        let (mut runs, mut best, mut bestpre, mut bestper) = (0, 0, 0, 0);
        let points: Vec<usize> = (0..n).collect();
        for g in product(&points, n) {
            for x in 0..n {
                runs += 1;
                let a = period_by_visit_map(&g, x);
                if Some(a) != period_by_scan(&g, x, n) {
                    disagreements += 1;
                }
                if a.0 + a.1 > n {
                    exceeds += 1;
                }
                best = best.max(a.0 + a.1);
                bestpre = bestpre.max(a.0);
                bestper = bestper.max(a.1);
            }
        }
        out.push((format!("runs_B_n{n}"), runs));
        out.push((format!("largest_sum_B_n{n}"), best as i64));
        if n == max_n {
            out.push((format!("largest_preperiod_B_n{n}"), bestpre as i64));
            out.push((format!("largest_period_B_n{n}"), bestper as i64));
        }
    }
    out.insert(0, ("sum_exceeds_carrier_B".into(), exceeds));
    out.insert(0, ("disagreements_B".into(), disagreements));
    out
}

/// The n-cycle y -> y + 1 mod n (Lean `cyc n`).
pub fn cycle_map(n: usize) -> Vec<usize> {
    (0..n).map(|y| if y + 1 == n { 0 } else { y + 1 }).collect()
}

pub fn chain_map(n: usize) -> Vec<usize> {
    (0..n).map(|y| (y + 1).min(n - 1)).collect()
}

/// The n-cycle from 0 has (0, n); the chain from 0 has (n - 1, 1); both sum to n. Also the
/// 4-cycle orbit is t mod 4 for t < 8 (cycle_fixture_four).
pub fn cycle_and_chain_attain(max_n: usize) -> bool {
    (1..=max_n).all(|n| period_by_visit_map(&cycle_map(n), 0) == (0, n) && period_by_visit_map(&chain_map(n), 0) == (n - 1, 1))
        && orbit_states(&cycle_map(4), 0, 8) == (0..8).map(|t| t % 4).collect::<Vec<_>>()
}

/// Program (1,1,1) (operation 1 enabled everywhere): datum orbit 0,1,2,0,... so by hand
/// preperiod 0, period 3 and tape[t] = t mod 3. Compared directly, not through the helper.
pub fn valid_control() -> bool {
    let choice = [1i8, 1, 1];
    let g = function_table(&choice, &OPS);
    let tape = realised_tape(&choice, &OPS, 0, FUEL);
    let by_hand: Vec<usize> = (0..=FUEL).map(|t| t % 3).collect();
    period_by_visit_map(&g, 0) == (0, 3) && period_by_scan(&g, 0, 3) == Some((0, 3)) && tape == by_hand
}

/// Claim period/2 on a named run of period 2 or 3 (3 -> claim 1); the tape check must refuse.
pub fn refused_halved_period(run: Option<&Run>) -> bool {
    let Some((choice, start)) = run else { return false };
    let g = function_table(choice, &OPS);
    let (pre, per) = period_by_visit_map(&g, *start);
    let claimed = per / 2;
    if claimed < 1 {
        return false;
    }
    let tape = realised_tape(choice, &OPS, *start, FUEL);
    tape_repeats(&tape, pre, per) && !tape_repeats(&tape, pre, claimed)
}

/// All (i, k), 0 <= i, 1 <= k, i, k <= 2n, with orbit(i + k + t) = orbit(i + t) for every
/// t < 3n (a full window: the orbit is eventually periodic with period at most n).
pub fn admissible_pairs(g: &[usize], x: usize, n: usize) -> Vec<(usize, usize)> {
    let st = orbit_states(g, x, 7 * n + 1);
    (0..=2 * n).flat_map(|i| (1..=2 * n).map(move |k| (i, k))).filter(|(i, k)| (0..3 * n).all(|t| st[i + k + t] == st[i + t])).collect()
}

/// Task: find a repetition in the orbit of x under g; class: g = the n-cycle, x = 0, every
/// admissible pair (i, k) with i, k <= 2n; cost: i + k. Every such pair has i + k >= n, so the
/// claim "i + k <= n - 1" is refuted for the n-cycle (n = 1..max_n); the least pair is (0, n).
pub fn refuted_smaller_bound(max_n: usize) -> bool {
    (1..=max_n).all(|n| {
        let pairs = admissible_pairs(&cycle_map(n), 0, n);
        pairs.iter().map(|(i, k)| i + k).min() == Some(n) && pairs.contains(&(0, n))
    })
}

fn run_json(run: &Option<Run>) -> J {
    match run {
        None => J::Null,
        Some((choice, start)) => J::Arr(vec![J::from(choice.clone()), J::from(*start)]),
    }
}

#[derive(Clone, Debug)]
pub struct Report {
    pub ok: bool,
    pub counts: Vec<(String, i64)>,
    pub checks: Vec<(&'static str, bool)>,
    pub cost: i64,
    pub named_period2_run: Option<Run>,
    pub named_period3_run: Option<Run>,
    /// (name, expected, got) of each disagreement; `None` is a missing count or a failed check.
    pub mismatches: Vec<(String, Option<i64>, Option<i64>)>,
}

impl Report {
    pub fn count(&self, name: &str) -> Option<i64> {
        self.counts.iter().find(|(k, _)| k == name).map(|(_, v)| *v)
    }

    pub fn to_json(&self) -> J {
        let is_check = |name: &str| self.checks.iter().any(|(k, _)| *k == name);
        let mism: Vec<J> = self
            .mismatches
            .iter()
            .map(|(k, e, g)| {
                let (e, g) = if is_check(k) { (J::from(true), J::from(false)) } else { (J::from(*e), J::from(*g)) };
                obj(vec![("count", J::from(k)), ("expected", e), ("got", g)])
            })
            .collect();
        let mut items: Vec<(String, J)> = self.counts.iter().map(|(k, v)| (k.clone(), J::from(*v))).collect();
        items.push(("checks".into(), J::Obj(self.checks.iter().map(|(k, v)| (k.to_string(), J::from(*v))).collect())));
        items.push(("label".into(), J::from(LABEL)));
        items.push(("bound".into(), J::from(BOUND)));
        items.push(("cost".into(), J::from(self.cost)));
        items.push(("named_period2_run".into(), run_json(&self.named_period2_run)));
        items.push(("named_period3_run".into(), run_json(&self.named_period3_run)));
        items.push(("mismatches".into(), J::Arr(mism)));
        items.push(("ok".into(), J::from(self.ok)));
        J::Obj(items)
    }
}

pub fn run_checks(expected: &[(&str, i64)]) -> Report {
    let a = census_a();
    let b = census_b(5);
    let mut counts = a.counts.clone();
    counts.extend(b.iter().cloned());
    let get = |name: &str| counts.iter().find(|(k, _)| k == name).map(|(_, v)| *v);
    let mut mismatches: Vec<(String, Option<i64>, Option<i64>)> =
        expected.iter().filter(|(k, e)| get(k) != Some(*e)).map(|(k, e)| (k.to_string(), Some(*e), get(k))).collect();
    let checks = vec![
        ("valid_control", valid_control()),
        ("cycle_chain_attain", cycle_and_chain_attain(5)),
        ("refused_halved_period_2", refused_halved_period(a.named_period2_run.as_ref())),
        ("refused_halved_period_3", refused_halved_period(a.named_period3_run.as_ref())),
        ("refuted_bound_n_minus_1", refuted_smaller_bound(5)),
    ];
    mismatches.extend(checks.iter().filter(|(_, v)| !v).map(|(k, _)| (k.to_string(), None, None)));
    let cost = get("runs_A").unwrap_or(0) + (1..=5).map(|n| get(&format!("runs_B_n{n}")).unwrap_or(0)).sum::<i64>();
    Report { ok: mismatches.is_empty(), counts, checks, cost, named_period2_run: a.named_period2_run, named_period3_run: a.named_period3_run, mismatches }
}

/// The two lines the check prints: the result object (sorted keys) and PASS or FAIL.
pub fn render(res: &Report) -> String {
    format!("{}\n{}\n", res.to_json().dumps(Style::SORTED), if res.ok { "PASS" } else { "FAIL" })
}

pub fn main() -> i32 {
    let res = run_checks(&EXPECTED);
    print!("{}", render(&res));
    i32::from(!res.ok)
}
