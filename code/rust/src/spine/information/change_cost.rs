//! DER-88, DER-99, DER-97. Exact change minima on the two-relation change system: the
//! state itself costs its size, the pair-excess class costs `n + sum |excess|`, and the
//! seed-23 class costs `n` plus the least shift sum.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.PairExcessCost` (DER-88): `Atom`, `St`, `WF`, `size`, `addTerm`,
//!   `add`, `remove`, `glue`, `St.identify`, `Step`, `Reach`, `plain`, `Same`, `excess`,
//!   `phi`, `same_iff_excess`, `phi_eq_excess`, `Step.phi_le`, `Step.phi_parity`,
//!   `Step.not_same`, `fewest_changes`, `first_change_adds_term`, `two_changes_return`,
//!   `fixture_phi_lt_size`.
//! * `WitnessedDifference.TwoRelationChangeCost` (DER-99): `step_parity`, `reach_parity`,
//!   `IsMin`, `size_le_length`, `fewest_changes_size`, `result_iff`,
//!   `nonwf_not_a_result`, `one_term_costs_not_sum`, `non_shortest_uses_removal`,
//!   `exact_vs_result`.
//! * `WitnessedDifference.GaugeCostDistance` (DER-97): `raise`, `Same3`, `Cost3`,
//!   `shiftSum`, `cost3_iff_min`, `loops_and_two_way_do_not_fix_the_cost` (12 and 6),
//!   `four_single_terms_do_not_find_the_fewest`, `fewest_step_fixture`,
//!   `phi_cost_without_fewest`, `same23_needs_window`.
//!
//! Legacy source: new, no legacy Rust source. The Lean modules rebuild H3V7N5QF at
//! e38945d146faaa2c60dcae96cb6b6c6c5123bf38 (`lean4/Ninth`, `lean4_core/Twentysecond`,
//! `lean4_core/Twentythird`); that repository is not among the legacy Rust references.
//!
//! Minima (task, comparison class, cost measure). In all three the comparison class is
//! every finite sequence of the four changes from the empty state (add a term, add an
//! assertion between present terms, remove an asserted atom, identify two different
//! present terms) and the cost measure is the number of changes.
//! * DER-99, task: reach the well-formed state `g` itself. Minimum `g.size`.
//! * DER-88, task: reach some state with the same term count and the same pair excess
//!   (`Same`). Minimum `phi g = n + sum |excess|`.
//! * DER-97, task: reach some state equal to `g` up to a gradient shift of the excess
//!   (`Same3`). Minimum `n + min over g of shiftSum`.
//!
//! The kernel is a breadth-first search of the change system to a bounded depth, compared
//! with the closed forms. A mechanised mirror on the states within the bound, not a proof.

use std::collections::{BTreeMap, VecDeque};

/// Lean `Atom`: relation (`0` for `r`, `1` for `s`) and two term indices.
pub type Atom = (u8, u8, u8);

/// Lean `glue n u v w`: send `v` to `u`, then move the last index `n - 1` into the hole `v`.
pub fn glue(n: u8, u: u8, v: u8, w: u8) -> u8 {
    let w1 = if w == v { u } else { w };
    if w1 == n - 1 { v } else { w1 }
}

/// Lean `St`, with the assertion list kept sorted (a multiset).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct St {
    pub n: u8,
    pub atoms: Vec<Atom>,
}

impl St {
    pub fn new(n: u8, mut atoms: Vec<Atom>) -> St {
        atoms.sort_unstable();
        St { n, atoms }
    }
    pub fn empty() -> St {
        St::new(0, vec![])
    }
    /// Lean `WF`.
    pub fn wf(&self) -> bool {
        self.atoms.iter().all(|a| a.1 < self.n && a.2 < self.n)
    }
    /// Lean `size = n + A.length`.
    pub fn size(&self) -> usize {
        self.n as usize + self.atoms.len()
    }
    /// Lean `excess G x y`: count of `r x y` minus count of `s x y`.
    pub fn excess(&self, x: u8, y: u8) -> i64 {
        self.atoms.iter().map(|a| if (a.1, a.2) == (x, y) { if a.0 == 0 { 1 } else { -1 } } else { 0 }).sum()
    }
    /// The excess table on the present terms.
    pub fn excess_table(&self) -> Vec<Vec<i64>> {
        (0..self.n).map(|x| (0..self.n).map(|y| self.excess(x, y)).collect()).collect()
    }
    /// Lean `phi G = n + (plain G.A).length`, computed as `n + sum |excess|`
    /// (`phi_eq_excess`, for well-formed states).
    pub fn phi(&self) -> usize {
        self.n as usize + self.excess_table().iter().flatten().map(|e| e.unsigned_abs() as usize).sum::<usize>()
    }
    /// Lean `Same G H` for well-formed states (`same_iff_excess`).
    pub fn same(&self, h: &St) -> bool {
        self.n == h.n && self.excess_table() == h.excess_table()
    }
    /// Lean `St.identify G u v` with `glue`.
    pub fn identify(&self, u: u8, v: u8) -> St {
        let n = self.n;
        St::new(n - 1, self.atoms.iter().map(|a| (a.0, glue(n, u, v, a.1), glue(n, u, v, a.2))).collect())
    }
    /// Lean `raise G x`: add `r x k` and `s k x` for every other present term `k`.
    pub fn raise(&self, x: u8) -> St {
        let mut atoms = self.atoms.clone();
        for k in (0..self.n).filter(|k| *k != x) {
            atoms.push((0, x, k));
            atoms.push((1, k, x));
        }
        St::new(self.n, atoms)
    }
    /// Lean `Step G H`: every state one change away.
    pub fn steps(&self) -> Vec<St> {
        let mut out = vec![St::new(self.n + 1, self.atoms.clone())];
        for q in 0..2u8 {
            for x in 0..self.n {
                for y in 0..self.n {
                    let mut a = self.atoms.clone();
                    a.push((q, x, y));
                    out.push(St::new(self.n, a));
                }
            }
        }
        for i in 0..self.atoms.len() {
            if i == 0 || self.atoms[i] != self.atoms[i - 1] {
                let mut a = self.atoms.clone();
                a.remove(i);
                out.push(St::new(self.n, a));
            }
        }
        for u in 0..self.n {
            for v in 0..self.n {
                if u != v {
                    out.push(self.identify(u, v));
                }
            }
        }
        out
    }
}

/// Fewest changes from the empty state to every state within `depth` changes
/// (Lean `IsMin (Reach empty g)`, exact for every state in the map).
pub fn distances(depth: usize) -> BTreeMap<St, usize> {
    let mut dist = BTreeMap::new();
    let mut queue = VecDeque::new();
    dist.insert(St::empty(), 0usize);
    queue.push_back(St::empty());
    while let Some(g) = queue.pop_front() {
        let d = dist[&g];
        if d == depth {
            continue;
        }
        for h in g.steps() {
            if !dist.contains_key(&h) {
                dist.insert(h.clone(), d + 1);
                queue.push_back(h);
            }
        }
    }
    dist
}

/// Lean `shiftSum G g = sum over x, y of |excess G x y + (g x - g y)|`.
pub fn shift_sum(ex: &[Vec<i64>], g: &[i64]) -> usize {
    let n = ex.len();
    (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).map(|(x, y)| (ex[x][y] + g[x] - g[y]).unsigned_abs() as usize).sum()
}

/// The least shift sum and a minimiser with `g 0 = 0`, by search over shifts in
/// `-range..=range` (a shift only helps while it cancels excess, so `range` at least the
/// largest `|excess|` row sum suffices for the fixtures here; the bound is the caller's).
pub fn least_shift(ex: &[Vec<i64>], range: i64) -> (usize, Vec<i64>) {
    let n = ex.len();
    if n == 0 {
        return (0, vec![]);
    }
    let w = (2 * range + 1) as usize;
    let mut best = (usize::MAX, vec![0; n]);
    for code in 0..w.pow(n as u32 - 1) {
        let g: Vec<i64> = std::iter::once(0)
            .chain((0..n - 1).map(|i| (code / w.pow(i as u32) % w) as i64 - range))
            .collect();
        let s = shift_sum(ex, &g);
        if s < best.0 {
            best = (s, g);
        }
    }
    best
}

/// The closed form of Lean `cost3_iff_min`: `n + least shift sum`.
pub fn cost3(g: &St, range: i64) -> usize {
    g.n as usize + least_shift(&g.excess_table(), range).0
}

/// Lean `state_of_shift`: the plain state whose excess is `ex` shifted by `g`.
pub fn state_of_shift(ex: &[Vec<i64>], g: &[i64]) -> St {
    let n = ex.len();
    let mut atoms = Vec::new();
    for x in 0..n {
        for y in 0..n {
            let e = ex[x][y] + g[x] - g[y];
            for _ in 0..e.unsigned_abs() {
                atoms.push((u8::from(e < 0), x as u8, y as u8));
            }
        }
    }
    St::new(n as u8, atoms)
}

#[cfg(test)]
mod tests {
    use super::*;

    const R: u8 = 0;
    const S: u8 = 1;

    fn one_term() -> St {
        St::new(1, vec![])
    }
    fn pair_state() -> St {
        St::new(1, vec![(R, 0, 0), (S, 0, 0)])
    }

    #[test]
    fn fewest_changes_is_size() {
        // DER-99 fewest_changes_size, size_le_length, result_iff, step_parity,
        // first_change_adds_term: within 6 changes every reached state is well formed and
        // its distance is its size; every edge flips the parity of the size.
        let dist = distances(6);
        assert!(dist.len() > 1000);
        for (g, &d) in &dist {
            assert!(g.wf());
            assert_eq!(d, g.size(), "{g:?}");
            if d < 6 {
                for h in g.steps() {
                    assert_eq!((g.size() + h.size()) % 2, 1);
                    assert!(!g.same(&h));
                    assert!(h.phi() <= g.phi() + 1);
                    assert_eq!((g.phi() + h.phi()) % 2, 1);
                }
            }
        }
        assert_eq!(St::empty().steps(), vec![one_term()]);
        // nonwf_not_a_result
        let bad = St::new(0, vec![(R, 0, 0)]);
        assert!(!bad.wf() && !dist.contains_key(&bad));
        // every well-formed state with n <= 2 and size <= 4 is a result
        for a in 0..8u8 {
            for b in 0..8u8 {
                let atom = |c: u8| (c & 1, (c >> 1) & 1, (c >> 2) & 1);
                assert!(dist.contains_key(&St::new(2, vec![atom(a), atom(b)])));
            }
        }
    }

    #[test]
    fn pair_excess_minimum() {
        // DER-88 fewest_changes: the fewest changes to reach some state Same as G is phi G.
        // Group the states within 6 changes by (n, excess table).
        let dist = distances(6);
        let mut class_min: BTreeMap<(u8, Vec<Vec<i64>>), usize> = BTreeMap::new();
        for (g, &d) in &dist {
            let e = class_min.entry((g.n, g.excess_table())).or_insert(usize::MAX);
            *e = (*e).min(d);
        }
        for (g, _) in &dist {
            assert_eq!(class_min[&(g.n, g.excess_table())], g.phi(), "{g:?}");
            assert!(g.phi() <= g.size());
            assert_eq!(g.phi() % 2, g.size() % 2);
        }
    }

    #[test]
    fn fixtures_22_and_two_relation() {
        // two_changes_return, fixture_phi_lt_size, exact_vs_result, one_term_costs_not_sum,
        // non_shortest_uses_removal.
        let dist = distances(4);
        let (one, pair) = (one_term(), pair_state());
        assert!(pair.same(&one));
        assert_eq!((pair.phi(), pair.size()), (1, 3));
        assert_eq!(dist[&pair], 3);
        assert_eq!(dist[&one], 1);
        // both parts of oneTerm are oneTerm (no atoms), each costs 1; 1 + 1 != 1
        assert_ne!(dist[&one] + dist[&one], dist[&one]);
        // a longer route to oneTerm exists (add, add atom, remove): length 3 != size 1
        let via = St::new(1, vec![(R, 0, 0)]);
        assert!(one.steps().contains(&via) && via.steps().contains(&one));
    }

    #[test]
    fn seed23_cost_by_search() {
        // DER-97 cost3_iff_min on the states with n <= 2 within 6 changes and n = 3
        // within 5: every state H needs at least n + least shift sum changes (lower
        // bound over its Same3 class), and the shifted plain state attains it.
        let dist = distances(6);
        for (h, &d) in &dist {
            if h.n > 3 || (h.n == 3 && d > 5) {
                continue;
            }
            let ex = h.excess_table();
            let (least, g) = least_shift(&ex, 6);
            let c = h.n as usize + least;
            assert!(c <= d, "{h:?}");
            let attained = state_of_shift(&ex, &g);
            assert_eq!(attained.size(), c);
            assert_eq!(dist.get(&attained), Some(&c));
        }
    }

    #[test]
    fn seed23_fixtures() {
        // loops_and_two_way_do_not_fix_the_cost: Cost3 triTwelve 12, Cost3 triSix 6 with
        // equal loops and equal two-way sums; fewest_step_fixture; phi_cost_without_fewest.
        let tri12 = St::new(3, vec![
            (R, 0, 1), (R, 0, 1), (R, 1, 2), (R, 1, 2), (R, 2, 0), (R, 2, 0), (S, 1, 0), (S, 2, 1), (S, 0, 2),
        ]);
        let tri6 = St::new(3, vec![(R, 0, 1), (R, 1, 2), (R, 2, 0)]);
        for x in 0..3 {
            assert_eq!(tri12.excess(x, x), tri6.excess(x, x));
            for y in 0..3 {
                assert_eq!(tri12.excess(x, y) + tri12.excess(y, x), tri6.excess(x, y) + tri6.excess(y, x));
            }
        }
        assert_eq!(cost3(&tri12, 9), 12);
        assert_eq!(cost3(&tri6, 9), 6);
        assert_eq!(cost3(&St::new(2, vec![]), 4), 2);
        assert_eq!(cost3(&St::new(3, vec![]), 4), 3);
        let loop_pair = St::new(2, vec![(R, 0, 0), (S, 0, 0)]);
        assert_eq!(cost3(&loop_pair, 4), loop_pair.phi());
        assert!(loop_pair.phi() < loop_pair.size());
    }

    #[test]
    fn four_single_terms_do_not_find_the_fewest() {
        // raising any single term (or all but one) does not lower phi of fourWitness, yet
        // raising the set {0, 3} lowers it by 2; pairK 1 = raise of two bare terms is
        // Same3 to them and not Same (same23_needs_window).
        let fw = St::new(4, vec![(R, 2, 3), (S, 0, 1), (S, 0, 2), (S, 3, 1), (S, 3, 2)]);
        assert!(fw.wf());
        for x in 0..4u8 {
            assert!(fw.phi() <= fw.raise(x).phi());
            let all_but = (0..4u8).filter(|y| *y != x).fold(fw.clone(), |g, y| g.raise(y));
            assert!(fw.phi() <= all_but.phi());
        }
        assert_eq!(fw.raise(0).raise(3).phi() + 2, fw.phi());
        assert!(cost3(&fw, 3) < fw.phi());
        let bare = St::new(2, vec![]);
        let pair_k1 = bare.raise(0);
        assert!(!pair_k1.same(&bare));
        assert_eq!(cost3(&pair_k1, 4), cost3(&bare, 4));
        assert_eq!(least_shift(&pair_k1.excess_table(), 4).0, 0);
    }
}
