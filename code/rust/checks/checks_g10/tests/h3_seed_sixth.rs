//! Sixth-seed finite check, enumerated.
//!
//! Pin `dbccpage/H3V7N5QF` `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/sixth/explore.py`, `code/sixth/changes.py`, `code/sixth/cost.py`,
//! `code/sixth/state.py` (via `code/fourth/state.py` `canonical`), `code/fifth/cost.py`
//! `lost`, `code/sixth/evidence.py` `two_term_round_count`, and ledger K4 / D8 / D17
//! in `paper/sixth/claim_ledger.md`.
//!
//! The attempt totals are the size of the explored change lists. They are not a
//! constant returned in place of that walk.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Identify,
    Remove,
    AddTerm,
    AddAssertion,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Change {
    kind: Kind,
    x: usize,
    y: usize,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct MState {
    n: usize,
    names: Option<(usize, usize)>,
    mult: Vec<u32>,
}

fn given(bra: bool, anchored: bool) -> MState {
    let mut mult = vec![0; 4];
    mult[1] = 1;
    if bra {
        mult[2] = 1;
    }
    MState {
        n: 2,
        names: if anchored { Some((0, 1)) } else { None },
        mult,
    }
}

impl MState {
    fn mult_of(&self, x: usize, y: usize) -> u32 {
        self.mult[x * self.n + y]
    }

    fn size(&self) -> u32 {
        self.n as u32 + self.mult.iter().sum::<u32>()
    }

    fn distinct(&self) -> u32 {
        self.mult.iter().filter(|k| **k > 0).count() as u32
    }

    fn legal(&self) -> bool {
        (0..self.n).all(|i| self.mult_of(i, i) == 0)
    }

    fn related_pairs(&self) -> u32 {
        let mut c = 0;
        for x in 0..self.n {
            for y in (x + 1)..self.n {
                if self.mult_of(x, y) > 0 || self.mult_of(y, x) > 0 {
                    c += 1;
                }
            }
        }
        c
    }
}

fn binom(n: u32, k: u32) -> u32 {
    if k > n {
        return 0;
    }
    let mut acc = 1u32;
    for i in 0..k {
        acc = acc * (n - i) / (i + 1);
    }
    acc
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn rec(prefix: &mut Vec<usize>, left: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if left.is_empty() {
            out.push(prefix.clone());
            return;
        }
        for i in 0..left.len() {
            let x = left.remove(i);
            prefix.push(x);
            rec(prefix, left, out);
            prefix.pop();
            left.insert(i, x);
        }
    }
    let mut left: Vec<usize> = (0..n).collect();
    let mut out = Vec::new();
    rec(&mut Vec::new(), &mut left, &mut out);
    out
}

fn canonical(state: &MState) -> MState {
    let n = state.n;
    let mut best: Option<(usize, usize, Vec<u32>)> = None;
    for p in permutations(n) {
        let mut mult = vec![0u32; n * n];
        for x in 0..n {
            for y in 0..n {
                mult[p[x] * n + p[y]] = state.mult[x * n + y];
            }
        }
        let (a, b) = match state.names {
            None => (0, 0),
            Some((na, nb)) => (p[na], p[nb]),
        };
        let cand = (a, b, mult);
        if best.as_ref().map(|b| cand < *b).unwrap_or(true) {
            best = Some(cand);
        }
    }
    let (a, b, mult) = best.expect("a rewriting exists");
    MState {
        n,
        names: state.names.map(|_| (a, b)),
        mult,
    }
}

fn changes(state: &MState) -> Vec<Change> {
    let n = state.n;
    let mut out = Vec::new();
    for x in 0..n {
        for y in (x + 1)..n {
            out.push(Change { kind: Kind::Identify, x, y });
        }
    }
    for x in 0..n {
        for y in 0..n {
            if state.mult_of(x, y) > 0 {
                out.push(Change { kind: Kind::Remove, x, y });
            }
        }
    }
    out.push(Change { kind: Kind::AddTerm, x: 0, y: 0 });
    for x in 0..n {
        for y in 0..n {
            out.push(Change { kind: Kind::AddAssertion, x, y });
        }
    }
    out
}

fn identification_map(n: usize, x: usize, y: usize) -> Vec<usize> {
    (0..n)
        .map(|t| if t == y { x } else if t > y { t - 1 } else { t })
        .collect()
}

fn perform(state: &MState, change: Change) -> MState {
    match change.kind {
        Kind::AddTerm => {
            let n2 = state.n + 1;
            let mut grown = vec![0u32; n2 * n2];
            for u in 0..state.n {
                for v in 0..state.n {
                    grown[u * n2 + v] = state.mult_of(u, v);
                }
            }
            MState { n: n2, names: state.names, mult: grown }
        }
        Kind::AddAssertion => {
            let mut mult = state.mult.clone();
            mult[change.x * state.n + change.y] += 1;
            MState { n: state.n, names: state.names, mult }
        }
        Kind::Remove => {
            let mut mult = state.mult.clone();
            mult[change.x * state.n + change.y] -= 1;
            MState { n: state.n, names: state.names, mult }
        }
        Kind::Identify => {
            let q = identification_map(state.n, change.x, change.y);
            let n2 = state.n - 1;
            let mut mult = vec![0u32; n2 * n2];
            for u in 0..state.n {
                for v in 0..state.n {
                    let k = state.mult_of(u, v);
                    if k > 0 {
                        mult[q[u] * n2 + q[v]] += k;
                    }
                }
            }
            let names = state.names.map(|(a, b)| (q[a], q[b]));
            MState { n: n2, names, mult }
        }
    }
}

fn given_size(bra: bool) -> u32 {
    if bra { 4 } else { 3 }
}

fn m0(bra: bool) -> u32 {
    if bra { 2 } else { 1 }
}

fn lost6(state: &MState, bra: bool) -> u32 {
    let (a, b) = state.names.expect("anchored lost");
    let m0 = m0(bra);
    if a == b {
        m0 + 1 - state.mult_of(a, a).min(m0)
    } else {
        let mut lost = u32::from(state.mult_of(a, b) == 0);
        if bra && state.mult_of(b, a) == 0 {
            lost += 1;
        }
        lost
    }
}

fn lost5(state: &MState, bra: bool) -> u32 {
    let (a, b) = state.names.expect("anchored lost");
    let m0 = m0(bra);
    if a == b {
        1 + m0
    } else {
        let mut lost = u32::from(state.mult_of(a, b) == 0);
        if bra && state.mult_of(b, a) == 0 {
            lost += 1;
        }
        lost
    }
}

fn has_off_diagonal(state: &MState) -> bool {
    (0..state.n).any(|x| (0..state.n).any(|y| x != y && state.mult_of(x, y) > 0))
}

fn has_two_way(state: &MState) -> bool {
    (0..state.n).any(|x| {
        (0..state.n).any(|y| x != y && state.mult_of(x, y) > 0 && state.mult_of(y, x) > 0)
    })
}

fn largest_xrx(state: &MState) -> u32 {
    (0..state.n).map(|i| state.mult_of(i, i)).max().unwrap_or(0)
}

fn lost_free(state: &MState, bra: bool) -> u32 {
    let m0 = m0(bra);
    let merged = m0 + 1 - largest_xrx(state).min(m0);
    if state.n < 2 {
        return merged;
    }
    let apart = if bra {
        if has_two_way(state) {
            0
        } else if has_off_diagonal(state) {
            1
        } else {
            2
        }
    } else if has_off_diagonal(state) {
        0
    } else {
        1
    };
    apart.min(merged)
}

fn fifth_fewest(state: &MState, bra: bool) -> i64 {
    i64::from(state.size()) - i64::from(given_size(bra)) + 2 * i64::from(lost5(state, bra))
}

fn fewest(state: &MState, bra: bool) -> i64 {
    let lost = if state.names.is_some() {
        lost6(state, bra)
    } else {
        lost_free(state, bra)
    };
    // `size` can fall below the given size when two terms become one. The pin
    // cost is that signed difference (`code/sixth/cost.py`), not a wrapping `u32`.
    i64::from(state.size()) - i64::from(given_size(bra)) + 2 * i64::from(lost)
}

fn cost6_abs(state: &MState, bra: bool) -> u32 {
    state.size() + 2 * lost6(state, bra)
}

fn cost5_abs(state: &MState, bra: bool) -> u32 {
    state.size() + 2 * lost5(state, bra)
}

fn attempt_formula(state: &MState) -> (u32, u32) {
    let n = state.n as u32;
    let total = binom(n, 2) + state.distinct() + 1 + n * n;
    let xrx = if state.legal() {
        n + state.related_pairs()
    } else {
        0
    };
    (total, xrx)
}

fn two_term_round_count(bra: bool, r: i64) -> u32 {
    let c = |n: i64, k: i64| -> u32 {
        if n < 0 || k < 0 {
            0
        } else {
            binom(n as u32, k as u32)
        }
    };
    if !bra {
        let one = match r {
            0 => 0,
            1 => 1,
            2 => 2,
            _ => 1,
        };
        c(r + 3, 3) + c(r + 1, 2) + one + c(r - 1, 2) + c(r + 1, 3)
    } else {
        let one = match r {
            0 => 0,
            1 => 1,
            2 => 2,
            3 => 2,
            _ => 1,
        };
        let both_missing = if r >= 2 { (r - 1) as u32 } else { 0 };
        c(r + 3, 3) + 2 * c(r + 1, 2) + both_missing + one + c(r - 2, 2) + c(r - 1, 2) + c(r + 1, 3)
    }
}

struct Run {
    attempts: u32,
    xrx: u32,
    new_per_round: Vec<u32>,
    results: usize,
    frontier: u32,
    states_at_bound_attempted: u32,
    round_keeps: u32,
    cost_rises_past_one: u32,
    formula_mismatches: u32,
    xrx_formula_mismatches: u32,
    round_cost_mismatches: u32,
    fifth_disagreement_mismatches: u32,
    loops_reached: u32,
    /// One-term states, as `(loop multiplicity, round)`.
    one_term: Vec<(u32, u32)>,
}

fn makes_some_xrx(state: &MState, change: Change) -> bool {
    state.legal() && !perform(state, change).legal()
}

fn explore(anchored: bool, bra: bool, bound: usize, rounds: u32) -> Run {
    use std::collections::BTreeMap;
    let root = canonical(&given(bra, anchored));
    let mut depth: BTreeMap<MState, u32> = BTreeMap::new();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    let mut new_per_round = vec![1u32];
    let mut attempts = 0u32;
    let mut xrx = 0u32;
    let mut frontier = 0u32;
    let mut within: Vec<(MState, Change, MState)> = Vec::new();
    for _r in 1..=rounds {
        let mut found = Vec::new();
        for state in &wave {
            for change in changes(state) {
                let out = perform(state, change);
                attempts += 1;
                if makes_some_xrx(state, change) {
                    xrx += 1;
                }
                if out.n > bound {
                    frontier += 1;
                } else {
                    let out = canonical(&out);
                    if !depth.contains_key(&out) {
                        depth.insert(out.clone(), _r);
                        found.push(out.clone());
                    }
                    within.push((state.clone(), change, out));
                }
            }
        }
        wave = found;
        new_per_round.push(wave.len() as u32);
    }
    let mut formula_mismatches = 0u32;
    let mut xrx_formula_mismatches = 0u32;
    let mut states_at_bound_attempted = 0u32;
    for (state, round) in &depth {
        if *round >= rounds {
            continue;
        }
        if state.n == bound {
            states_at_bound_attempted += 1;
        }
        let listed = changes(state);
        let (total, xrx_expected) = attempt_formula(state);
        if listed.len() as u32 != total {
            formula_mismatches += 1;
        }
        let xrx_got = listed
            .iter()
            .filter(|c| makes_some_xrx(state, **c))
            .count() as u32;
        if xrx_got != xrx_expected {
            xrx_formula_mismatches += 1;
        }
    }
    let mut round_keeps = 0u32;
    let mut cost_rises_past_one = 0u32;
    for (state, _change, out) in &within {
        let before = fewest(state, bra);
        let after = fewest(out, bra);
        if before == after {
            round_keeps += 1;
        }
        if after > before + 1 {
            cost_rises_past_one += 1;
        }
    }
    let mut round_cost_mismatches = 0u32;
    let mut fifth_disagreement_mismatches = 0u32;
    let mut loops_reached = 0u32;
    let mut one_term = Vec::new();
    for (state, round) in &depth {
        if fewest(state, bra) != i64::from(*round) {
            round_cost_mismatches += 1;
        }
        if !state.legal() {
            loops_reached += 1;
        }
        if state.n == 1 {
            one_term.push((state.mult.first().copied().unwrap_or(0), *round));
        }
        if anchored {
            let (a, b) = state.names.expect("anchored");
            let disagrees = lost5(state, bra) != lost6(state, bra);
            let merged_loop = a == b && state.mult_of(a, a) >= 1;
            if disagrees != merged_loop {
                fifth_disagreement_mismatches += 1;
            }
        }
    }
    one_term.sort_unstable();
    Run {
        attempts,
        xrx,
        new_per_round,
        results: depth.len(),
        frontier,
        states_at_bound_attempted,
        round_keeps,
        cost_rises_past_one,
        formula_mismatches,
        xrx_formula_mismatches,
        round_cost_mismatches,
        fifth_disagreement_mismatches,
        loops_reached,
        one_term,
    }
}

fn assert_walk(run: &Run, label: &str) {
    assert_eq!(run.formula_mismatches, 0, "{label}: change count left the formula");
    assert_eq!(run.xrx_formula_mismatches, 0, "{label}: loop-making count left the formula");
    assert_eq!(run.round_cost_mismatches, 0, "{label}: a round differed from the sixth cost");
    assert_eq!(run.round_keeps, 0, "{label}: a change kept the round");
    assert_eq!(run.cost_rises_past_one, 0, "{label}: the sixth cost rose by more than one");
    assert_eq!(run.frontier, run.states_at_bound_attempted, "{label}: frontier is not one add-term per state at the bound");
    assert!(run.loops_reached > 0, "{label}: no loop was reached");
    let summed: u32 = run.new_per_round.iter().sum();
    assert_eq!(summed as usize, run.results, "{label}: round counts do not add up");
}

#[test]
fn h3_seed_sixth_ledger_finite_check() {
    let bound = 2;
    let rounds = 3;
    let anchored_no = explore(true, false, bound, rounds);
    let anchored_bra = explore(true, true, bound, rounds);
    let free_no = explore(false, false, bound, rounds);
    let free_bra = explore(false, true, bound, rounds);

    assert_walk(&anchored_no, "anchored, no bra");
    assert_walk(&anchored_bra, "anchored, bra");
    assert_walk(&free_no, "free, no bra");
    assert_walk(&free_bra, "free, bra");

    assert_eq!(anchored_no.fifth_disagreement_mismatches, 0);
    assert_eq!(anchored_bra.fifth_disagreement_mismatches, 0);

    // Ledger K4: full attempt logs at 2 terms and 3 rounds, every attempt performed.
    assert_eq!(anchored_no.attempts, 162);
    assert_eq!(anchored_bra.attempts, 212);
    assert_eq!(free_no.attempts, 124);
    assert_eq!(free_bra.attempts, 130);

    // D17 closed form, names kept, rounds 0 through 3.
    for r in 0..=3 {
        assert_eq!(anchored_no.new_per_round[r], two_term_round_count(false, r as i64), "no bra round {r}");
        assert_eq!(anchored_bra.new_per_round[r], two_term_round_count(true, r as i64), "bra round {r}");
    }
    // D17, free, no bra, the listed prefix.
    assert_eq!(free_no.new_per_round, vec![1, 6, 11, 19]);

    assert!(anchored_no.one_term.contains(&(1, 1)), "ara once is round 1 without bra");
    assert!(anchored_bra.one_term.contains(&(2, 1)), "ara twice is round 1 with bra");

    let direct = {
        let start = given(false, true);
        let merged = perform(&start, Change { kind: Kind::Identify, x: 0, y: 1 });
        (
            cost6_abs(&start, false),
            cost5_abs(&start, false),
            cost6_abs(&merged, false),
            cost5_abs(&merged, false),
            fewest(&merged, false),
            fifth_fewest(&merged, false),
        )
    };
    assert_eq!(direct, (3, 3, 4, 6, 1, 3));

    let direct_bra = {
        let start = given(true, true);
        let merged = perform(&start, Change { kind: Kind::Identify, x: 0, y: 1 });
        (
            merged.mult.clone(),
            fewest(&merged, true),
            fifth_fewest(&merged, true),
            cost6_abs(&merged, true),
            cost5_abs(&merged, true),
        )
    };
    assert_eq!(direct_bra, (vec![2], 1, 5, 5, 9));

    let added = perform(&given(false, true), Change { kind: Kind::AddAssertion, x: 0, y: 0 });
    assert!(!added.legal());
    assert_eq!(lost5(&added, false), lost6(&added, false));
}
