//! DER-500. The naturals recovered from succession, with the composition law priced.
//!
//! Mirrors the Lean module `WitnessedDifference.SuccessionNaturals`
//! (`fm/lean/Math/WitnessedDifference/SuccessionNaturals.lean`): `iter_bijective_iff`,
//! `boolRho_*`, `cycle_*`, `twoChain_*`, `loopSwap_*`, `plus_comm`,
//! `plus_assoc_exists`, `plus_cancel_right`, `plus_conical`, `count_unique`,
//! `forget_eq_iter`.
//!
//! Legacy source: none. This is a new derivation; no legacy Rust or Lean is ported.
//!
//! What the checks are: exact finite enumeration over small pointed step structures
//! (a carrier `0..size`, an origin and a step table). They mirror the Lean
//! countermodels and the occurrence count. They are finite checks, not proofs; the
//! general statements are the Lean theorems. The infinite model `twoChain` is
//! mirrored on a finite window and that limit is stated where it is used.

/// A finite pointed step structure: carrier `0..step.len()`, an origin and a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pointed {
    pub origin: usize,
    pub step: Vec<usize>,
}

impl Pointed {
    /// Builds a structure; `None` if the origin or a step value is outside the carrier.
    pub fn new(origin: usize, step: Vec<usize>) -> Option<Self> {
        let size = step.len();
        if origin >= size || step.iter().any(|&t| t >= size) {
            return None;
        }
        Some(Pointed { origin, step })
    }

    pub fn size(&self) -> usize {
        self.step.len()
    }

    /// `n` steps from `a` (Lean `stepN`).
    pub fn step_n(&self, n: usize, a: usize) -> usize {
        let mut x = a;
        for _ in 0..n {
            x = self.step[x];
        }
        x
    }

    /// `n` steps from the origin (Lean `iter`).
    pub fn iter(&self, n: usize) -> usize {
        self.step_n(n, self.origin)
    }

    /// Clause (I): the step is injective.
    pub fn step_injective(&self) -> bool {
        let mut seen = vec![false; self.size()];
        for &t in &self.step {
            if seen[t] {
                return false;
            }
            seen[t] = true;
        }
        true
    }

    /// Clause (O): the origin is not a step image.
    pub fn origin_fresh(&self) -> bool {
        self.step.iter().all(|&t| t != self.origin)
    }

    /// The elements reached from the origin, as a membership table.
    pub fn reached(&self) -> Vec<bool> {
        let mut seen = vec![false; self.size()];
        let mut x = self.origin;
        while !seen[x] {
            seen[x] = true;
            x = self.step[x];
        }
        seen
    }

    /// Clause (M) on a finite carrier: the least subset holding the origin and closed
    /// under the step is the whole carrier. This is the same as quantifying over all
    /// predicates, because that least subset is one of them and lies inside each.
    pub fn minimal(&self) -> bool {
        self.reached().into_iter().all(|b| b)
    }

    /// The first pair `m < n` with `iter(m) == iter(n)`. A finite carrier always has
    /// one (pigeonhole), so the iterate map from the naturals is never injective here.
    pub fn first_collision(&self) -> (usize, usize) {
        let mut first_seen = vec![usize::MAX; self.size()];
        let mut x = self.origin;
        let mut n = 0;
        loop {
            if first_seen[x] != usize::MAX {
                return (first_seen[x], n);
            }
            first_seen[x] = n;
            x = self.step[x];
            n += 1;
        }
    }

    /// All `c` with `Plus(a, b, c)`: `c = step_n(n, a)` for some `n` with `iter(n) == b`.
    /// Step counts up to `2 * size` cover every value, since both `iter` and
    /// `step_n(_, a)` are periodic after at most `size` steps with period at most `size`.
    pub fn plus_values(&self, a: usize, b: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for n in 0..=2 * self.size() {
            if self.iter(n) == b {
                let c = self.step_n(n, a);
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
        out.sort_unstable();
        out
    }

    /// The law is total: every pair has at least one sum.
    pub fn plus_total(&self) -> bool {
        (0..self.size()).all(|a| (0..self.size()).all(|b| !self.plus_values(a, b).is_empty()))
    }

    /// The law is single-valued: every pair has at most one sum.
    pub fn plus_functional(&self) -> bool {
        (0..self.size()).all(|a| (0..self.size()).all(|b| self.plus_values(a, b).len() <= 1))
    }

    /// The sum as a function, when the law is total and single-valued.
    pub fn plus_table(&self) -> Option<Vec<Vec<usize>>> {
        let mut table = Vec::with_capacity(self.size());
        for a in 0..self.size() {
            let mut row = Vec::with_capacity(self.size());
            for b in 0..self.size() {
                let values = self.plus_values(a, b);
                if values.len() != 1 {
                    return None;
                }
                row.push(values[0]);
            }
            table.push(row);
        }
        Some(table)
    }
}

/// Lean `boolRho`: origin 0, both elements step to 1. O and M hold, I fails.
pub fn bool_rho() -> Pointed {
    Pointed { origin: 0, step: vec![1, 1] }
}

/// Lean `cycle n`: `n + 1` elements, origin 0, step with wrap. I and M hold, O fails.
pub fn cycle(n: usize) -> Pointed {
    let size = n + 1;
    Pointed { origin: 0, step: (0..size).map(|i| if i + 1 < size { i + 1 } else { 0 }).collect() }
}

/// Lean `loopSwap`: origin 0 with a loop, 1 and 2 swap. I holds, O and M fail.
pub fn loop_swap() -> Pointed {
    Pointed { origin: 0, step: vec![0, 2, 1] }
}

/// An element of Lean `twoChain` (`Sum Nat Nat`), which is infinite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TwoChain {
    Left(u64),
    Right(u64),
}

/// The step of `twoChain`.
pub fn two_chain_step(x: TwoChain) -> TwoChain {
    match x {
        TwoChain::Left(k) => TwoChain::Left(k + 1),
        TwoChain::Right(k) => TwoChain::Right(k + 1),
    }
}

/// `n` steps of `twoChain` from `a`.
pub fn two_chain_step_n(n: u64, a: TwoChain) -> TwoChain {
    let mut x = a;
    for _ in 0..n {
        x = two_chain_step(x);
    }
    x
}

/// The iterate map of `twoChain` from the origin `Left(0)`.
pub fn two_chain_iter(n: u64) -> TwoChain {
    two_chain_step_n(n, TwoChain::Left(0))
}

/// Cancellation `a + c = b + c  =>  a = b` on a total single-valued table.
pub fn cancels_right(table: &[Vec<usize>]) -> bool {
    let size = table.len();
    (0..size).all(|a| (0..size).all(|b| (0..size).all(|c| table[a][c] != table[b][c] || a == b)))
}

/// Commutativity of a table.
pub fn commutes(table: &[Vec<usize>]) -> bool {
    let size = table.len();
    (0..size).all(|a| (0..size).all(|b| table[a][b] == table[b][a]))
}

/// Associativity of a table.
pub fn associates(table: &[Vec<usize>]) -> bool {
    let size = table.len();
    (0..size).all(|a| {
        (0..size).all(|b| (0..size).all(|c| table[table[a][b]][c] == table[a][table[b][c]]))
    })
}

/// Only the origin has an additive inverse: `a + b = origin` forces `a = b = origin`.
pub fn conical(table: &[Vec<usize>], origin: usize) -> bool {
    let size = table.len();
    (0..size).all(|a| (0..size).all(|b| table[a][b] != origin || (a == origin && b == origin)))
}

/// The count of a history: one step from zero for each occurrence, whatever it is.
/// Mirrors `forget_eq_iter` and `history_length_iter`.
pub fn count<T>(history: &[T]) -> u64 {
    let mut n = 0u64;
    for _ in history {
        n += 1;
    }
    n
}

/// All histories over the alphabet `0..letters` of length at most `max_len`.
pub fn histories(letters: u8, max_len: usize) -> Vec<Vec<u8>> {
    let mut all: Vec<Vec<u8>> = vec![Vec::new()];
    let mut layer: Vec<Vec<u8>> = vec![Vec::new()];
    for _ in 0..max_len {
        let mut next = Vec::new();
        for h in &layer {
            for x in 0..letters {
                let mut g = h.clone();
                g.push(x);
                next.push(g);
            }
        }
        all.extend(next.iter().cloned());
        layer = next;
    }
    all
}

/// A map from histories to naturals given by a weight per occurrence, summed. Every
/// map that is additive over append has this form, with weight `f([x])`.
pub fn weighted(weights: &[u64], history: &[u8]) -> u64 {
    history.iter().map(|&x| weights[x as usize]).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_rejects_out_of_range() {
        assert!(Pointed::new(2, vec![0, 1]).is_none());
        assert!(Pointed::new(0, vec![0, 2]).is_none());
        assert_eq!(Pointed::new(0, vec![1, 1]), Some(bool_rho()));
    }

    #[test]
    fn bool_rho_drops_injectivity_only() {
        let s = bool_rho();
        assert!(!s.step_injective());
        assert!(s.origin_fresh());
        assert!(s.minimal());
        // boolRho_iter_collision
        assert_eq!(s.iter(1), s.iter(2));
        assert_eq!(s.first_collision(), (1, 2));
    }

    #[test]
    fn bool_rho_cancellation_fails() {
        let s = bool_rho();
        let table = s.plus_table().expect("M gives a total single-valued law");
        // boolRho_cancel_fails: 0 + 1 = 1 + 1 = 1 while 0 != 1.
        assert_eq!(table[0][1], 1);
        assert_eq!(table[1][1], 1);
        assert!(!cancels_right(&table));
        assert!(commutes(&table));
        assert!(associates(&table));
        assert!(conical(&table, s.origin));
    }

    #[test]
    fn cycle_drops_origin_freshness_only() {
        for n in 0..8 {
            let s = cycle(n);
            assert!(s.step_injective());
            assert!(!s.origin_fresh());
            assert!(s.minimal());
            // cycle_iter_val and cycle_iter_wrap
            for k in 0..=n {
                assert_eq!(s.iter(k), k);
            }
            assert_eq!(s.iter(n + 1), s.iter(0));
            assert_eq!(s.first_collision(), (0, n + 1));
        }
    }

    #[test]
    fn cycle_law_is_a_group_law_and_not_conical() {
        for n in 0..8 {
            let s = cycle(n);
            let size = n + 1;
            let table = s.plus_table().expect("M gives a total single-valued law");
            for a in 0..size {
                for b in 0..size {
                    assert_eq!(table[a][b], (a + b) % size);
                }
            }
            assert!(commutes(&table));
            assert!(associates(&table));
            // plus_cancel_right needs I and coherence, not O.
            assert!(cancels_right(&table));
            // cycle_conical_fails for at least two elements: 1 + n = 0.
            if n >= 1 {
                assert_eq!(table[1][n], 0);
                assert!(!conical(&table, s.origin));
            } else {
                assert!(conical(&table, s.origin));
            }
        }
    }

    #[test]
    fn two_chain_drops_minimality_only_on_a_window() {
        const WINDOW: u64 = 200;
        // twoChain_injective and twoChain_fresh, on the window.
        let mut elements = Vec::new();
        for k in 0..WINDOW {
            elements.push(TwoChain::Left(k));
            elements.push(TwoChain::Right(k));
        }
        for &a in &elements {
            assert_ne!(two_chain_step(a), TwoChain::Left(0));
            for &b in &elements {
                assert!(two_chain_step(a) != two_chain_step(b) || a == b);
            }
        }
        // iter_twoChain: the iterate map stays in the left chain, so Right(0) is not
        // reached within the window. That it is never reached is the Lean theorem
        // twoChain_not_surjective, not this check.
        for n in 0..WINDOW {
            assert_eq!(two_chain_iter(n), TwoChain::Left(n));
            assert_ne!(two_chain_iter(n), TwoChain::Right(0));
        }
    }

    #[test]
    fn two_chain_law_is_one_sided() {
        // twoChain_comm_fails: Right(0) + Left(1) = Right(1) by one step.
        assert_eq!(two_chain_iter(1), TwoChain::Left(1));
        assert_eq!(two_chain_step_n(1, TwoChain::Right(0)), TwoChain::Right(1));
        // The other order needs a step count n with iter(n) = Right(0); none on the window.
        assert!((0..200).all(|n| two_chain_iter(n) != TwoChain::Right(0)));
    }

    #[test]
    fn loop_swap_law_is_not_single_valued() {
        let s = loop_swap();
        assert!(s.step_injective());
        assert!(!s.origin_fresh());
        assert!(!s.minimal());
        // loopSwap_not_functional: 2 + origin is both 2 (no step) and 1 (one step).
        assert_eq!(s.plus_values(2, 0), vec![1, 2]);
        assert!(!s.plus_functional());
        assert!(s.plus_table().is_none());
    }

    /// All pointed step structures on carriers of 1 to 4 elements, origin 0.
    fn all_structures(max_size: usize) -> Vec<Pointed> {
        let mut out = Vec::new();
        for size in 1..=max_size {
            let total = size.pow(size as u32);
            for code in 0..total {
                let mut step = Vec::with_capacity(size);
                let mut c = code;
                for _ in 0..size {
                    step.push(c % size);
                    c /= size;
                }
                out.push(Pointed { origin: 0, step });
            }
        }
        out
    }

    #[test]
    fn no_finite_structure_has_all_three_clauses() {
        // On a finite carrier an injective step is onto, so O fails whenever I holds.
        for s in all_structures(4) {
            assert!(!(s.step_injective() && s.origin_fresh() && s.minimal()));
            let (m, n) = s.first_collision();
            assert!(m < n && s.iter(m) == s.iter(n));
        }
    }

    #[test]
    fn prices_hold_over_all_small_structures() {
        for s in all_structures(4) {
            if s.minimal() {
                // plus_total, coherent_of_minimal, plus_comm, plus_assoc under M.
                let table = s.plus_table().expect("M gives a total single-valued law");
                assert!(commutes(&table));
                assert!(associates(&table));
                for a in 0..s.size() {
                    assert_eq!(table[a][s.origin], a);
                    assert_eq!(table[s.origin][a], a);
                    for b in 0..s.size() {
                        // plus_step_right
                        assert_eq!(table[a][s.step[b]], s.step[table[a][b]]);
                    }
                }
                // plus_cancel_right under I, plus_conical under O.
                if s.step_injective() {
                    assert!(cancels_right(&table));
                }
                if s.origin_fresh() {
                    assert!(conical(&table, s.origin));
                }
            } else {
                // Without M some element is not reached, so the law is not total.
                assert!(!s.plus_total());
            }
        }
    }

    #[test]
    fn two_is_the_least_carrier_dropping_only_injectivity() {
        // Task: a pointed step structure where O and M hold and I fails. Comparison
        // class: all structures on finite carriers of 1 to 4 elements. Cost measure:
        // carrier size. One element cannot satisfy O; boolRho does it with two.
        let found: Vec<usize> = all_structures(4)
            .into_iter()
            .filter(|s| s.origin_fresh() && s.minimal() && !s.step_injective())
            .map(|s| s.size())
            .collect();
        assert_eq!(found.iter().min(), Some(&2));
    }

    #[test]
    fn count_is_length_and_is_additive() {
        let all = histories(3, 4);
        assert_eq!(all.len(), 1 + 3 + 9 + 27 + 81);
        for a in &all {
            assert_eq!(count(a), a.len() as u64);
        }
        // count_append and count_single
        for a in &all {
            for b in &all {
                let mut ab = a.clone();
                ab.extend_from_slice(b);
                assert_eq!(count(&ab), count(a) + count(b));
            }
        }
        for x in 0..3u8 {
            assert_eq!(count(&[x]), 1);
        }
    }

    #[test]
    fn count_is_the_only_additive_map_with_unit_singletons() {
        // count_unique, on additive maps given by weights 0..=2 per occurrence: the
        // map agrees with the count on all histories exactly when every weight is 1.
        let all = histories(3, 4);
        for w0 in 0..=2u64 {
            for w1 in 0..=2u64 {
                for w2 in 0..=2u64 {
                    let weights = [w0, w1, w2];
                    let agrees = all.iter().all(|h| weighted(&weights, h) == count(h));
                    assert_eq!(agrees, weights == [1, 1, 1]);
                }
            }
        }
    }

    #[test]
    fn forgetting_occurrences_keeps_the_count() {
        // forget_eq_iter: replacing every occurrence by one mark keeps the count.
        for h in histories(3, 4) {
            let forgotten: Vec<()> = h.iter().map(|_| ()).collect();
            assert_eq!(count(&forgotten), count(&h));
        }
    }
}
