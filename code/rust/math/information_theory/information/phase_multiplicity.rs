//! DER-111. Reversal-invariant readouts separate at most N/2 + 1 values: an involution
//! orbit count.
//!
//! Lean module mirrored: `WitnessedDifference.PhaseMultiplicity`
//! (`fm/lean/Math/WitnessedDifference/PhaseMultiplicity.lean`): `neg`, `rep`, `Invariant`,
//! `Separates`, `Realizable`, `neg_neg`, `rep_le`, `rep_eq_iff`, `orbit_count`,
//! `rep_invariant`, `readout_factors`, `multiplicity_bound`, `rep_separates`,
//! `realizable_iff`, `signs_iff`, `three_needs_four`, `invariance_needed`,
//! `index_bound_needed`, `order_four_boundary`, `sign_pair`, `mu4_triple`,
//! `mu4_readout_invariant`, `mu4_readout_values`, `mu4_realizes_three`.
//!
//! Legacy source: new, no legacy Rust source. The Lean module reconstructs
//! 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b; nothing is ported from Rust.
//!
//! Bound (task, comparison class, cost measure). Task: give each of `k` chosen indices
//! below `N` a different readout value. Comparison class: integer readouts `r` on
//! `0..N` invariant under reversal `j -> (N - j) mod N`. Cost measure: the order `N`
//! (equivalently the number `k` of separated values). Realizable iff `2k - 2 <= N`
//! (truncated subtraction), that is `k <= N/2 + 1`.
//!
//! A mechanised mirror on small orders, not a proof.

/// Lean `neg N j = (N - j) % N` (for `N > 0`, `j <= N`).
pub fn neg(n: usize, j: usize) -> usize {
    (n - j) % n
}

/// Lean `rep N j = min j (N - j)`: the orbit representative.
pub fn rep(n: usize, j: usize) -> usize {
    j.min(n - j)
}

/// Lean `Invariant N r` for a readout given as a table of length `N`.
pub fn invariant(r: &[i64]) -> bool {
    let n = r.len();
    (0..n).all(|j| r[neg(n, j)] == r[j])
}

/// The number of reversal orbits on `0..N` (Lean `orbit_count`: `N / 2 + 1`).
pub fn orbit_count(n: usize) -> usize {
    let mut reps: Vec<usize> = (0..n).map(|j| rep(n, j)).collect();
    reps.sort_unstable();
    reps.dedup();
    reps.len()
}

/// The closed form of Lean `realizable_iff` (for `N > 0`): `2k - 2 <= N`.
pub fn realizable(n: usize, k: usize) -> bool {
    (2 * k).saturating_sub(2) <= n
}

/// The largest number of distinct values of an invariant readout `0..N -> 0..N`, by
/// exhaustive search over all tables (small `N` only).
pub fn max_separated_brute(n: usize) -> usize {
    let total = n.pow(n as u32);
    (0..total)
        .filter_map(|code| {
            let r: Vec<i64> = (0..n).map(|i| (code / n.pow(i as u32) % n) as i64).collect();
            if !invariant(&r) {
                return None;
            }
            let mut v = r.clone();
            v.sort_unstable();
            v.dedup();
            Some(v.len())
        })
        .max()
        .unwrap_or(0)
}

/// Lean `mu4Readout j = |1 + i^j|^2` over the Gaussian integers.
pub fn mu4_readout(j: usize) -> i64 {
    let (re, im): (i64, i64) = match j % 4 {
        0 => (1, 0),
        1 => (0, 1),
        2 => (-1, 0),
        _ => (0, -1),
    };
    (1 + re) * (1 + re) + im * im
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn involution_and_orbits() {
        // neg_neg, rep_le, rep_eq_iff, orbit_count, rep_invariant.
        for n in 1..=24usize {
            for j in 0..n {
                assert!(neg(n, j) < n);
                assert_eq!(neg(n, neg(n, j)), j);
                assert!(rep(n, j) <= n / 2);
                for j2 in 0..n {
                    assert_eq!(rep(n, j) == rep(n, j2), j2 == j || j2 == neg(n, j));
                }
            }
            assert_eq!(orbit_count(n), n / 2 + 1);
            let r: Vec<i64> = (0..n).map(|j| rep(n, j) as i64).collect();
            assert!(invariant(&r));
        }
    }

    #[test]
    fn multiplicity_bound_exhaustive() {
        // multiplicity_bound with rep_separates: for N <= 6 the best invariant readout
        // separates exactly N/2 + 1 values; realizable_iff agrees.
        for n in 1..=6usize {
            let best = max_separated_brute(n);
            assert_eq!(best, n / 2 + 1);
            for k in 0..=n + 1 {
                assert_eq!(realizable(n, k), k <= best, "N={n} k={k}");
            }
        }
    }

    #[test]
    fn named_cases() {
        // signs_iff (N = 2: k <= 2), three_needs_four, order_four_boundary.
        for k in 0..6 {
            assert_eq!(realizable(2, k), k <= 2);
        }
        for n in 1..12 {
            assert_eq!(realizable(n, 3), n >= 4);
        }
        assert!(realizable(4, 3) && !realizable(4, 4));
    }

    #[test]
    fn hypotheses_needed() {
        // invariance_needed: the identity readout on order 4 separates 4 > 4/2 + 1 and is
        // not invariant. index_bound_needed: on order 2 the indices [0, 1, 2] leave the range.
        let ident: Vec<i64> = (0..4).collect();
        assert!(!invariant(&ident));
        assert!(4 > 4 / 2 + 1);
        assert!(invariant(&[0, 1]));
        assert!([0usize, 1, 2].iter().any(|&j| j >= 2));
        assert!(3 > 2 / 2 + 1);
    }

    #[test]
    fn mu4_fixture() {
        // sign_pair (4 and 0), mu4_triple (4, 2, 0), mu4_readout_invariant,
        // mu4_readout_values, mu4_realizes_three.
        let r: Vec<i64> = (0..4).map(mu4_readout).collect();
        assert_eq!(r, vec![4, 2, 0, 2]);
        assert!(invariant(&r));
        assert_eq!(&r[..3], &[4, 2, 0]);
    }
}
