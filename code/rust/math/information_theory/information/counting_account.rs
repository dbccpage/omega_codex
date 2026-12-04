//! DER-83, DER-77, DER-78, DER-79, DER-81. The counting cost on declared sectors, the
//! two-sector counting account reaching 4, one-way independence, the capacity violation,
//! and the order-8 symmetry obstruction.
//!
//! Lean modules mirrored:
//! * `OmegaCodex.Core` (`fm/lean/OmegaCodex/Core.lean`, DER-83): `iabs`, `vadd`, `vsub`,
//!   `vsmul`, `weightedCount`, `counting_cost_forced`, `sector_bound`,
//!   `pairingOn_le_costOn`, `countCost`, `pairing`, `ProbeBound`, `chsh`, `prob4`,
//!   `pairing_le_countCost`, `pr_correlators`, `pr_account_reaches_four`,
//!   `prob4_normalized`, `prob4_marginal_left`, `prob4_marginal_right`, `prob4_nonneg`,
//!   `basis_defect_four`, `comparison_changes_total`, `countCost_double`,
//!   `countCapacity_doubling`, `e1_independent_of_fminus`, `fminus_not_independent_of_e1`,
//!   `e1_certificate_family`, `fminus_certificate_unique`, `nonneg_pairs_self_dual`,
//!   `nonneg_pair_splits`, `signed_permutation_of_counting_invariant`, `nlSwap_*`,
//!   `iabs_third_order_sum_zero`.
//! * `WitnessedDifference.CountingFailure` (DER-77, DER-78, DER-79): `tbl`, `corr`,
//!   `tbl_nonneg`, `tbl_normalised`, `marginal_first`, `marginal_second`,
//!   `readout_reaches_four`, `counting_defect_two_sector`, `independent_of_probe`,
//!   `independence_not_symmetric`, `ceiling_table_violates_capacity`,
//!   `all_agree_table_respects_capacity`, `two_point_sq_identity`, `sum_sq_le_two_mul`,
//!   `readout_sq_le_eight`.
//! * `WitnessedDifference.BookkeepingObstruction` (DER-81): `nonneg_pairs_self_dual`,
//!   `nonneg_splits_with_zero_pairing`, `cost_preserving_is_signed_permutation`.
//!
//! Legacy source: new, no legacy source. The Lean modules record no legacy revision; the
//! legacy Rust trees were searched by concept ("capacity", "counting", "chsh") and hold no
//! kernel for these integer tables.
//!
//! Bounds stated here (task, comparison class, cost measure). `pairing_le_countCost`:
//! task, read a staging `u` with one probe; comparison class, probes `z` within the
//! declared unit weights (`|z_i| <= 1`); measure, the pairing value; it never exceeds the
//! counting cost of `u`. `readout_sq_le_eight`: task, the four-probe readout total
//! `s = x + y`; comparison class, integer sector sums with `x^2 + y^2 <= 4`; measure,
//! `s^2`, at most 8.
//!
//! Quantified statements are checked on bounded integer grids: a mechanised mirror, not a
//! proof. Formal identities only; no physical claim.

/// A two-sector staging `(u false, u true)` (Lean `Staging Bool`).
pub type S2 = (i64, i64);

/// Lean `iabs`.
pub fn iabs(z: i64) -> i64 {
    if z >= 0 { z } else { -z }
}

pub const E1: S2 = (1, 0);
pub const E2: S2 = (0, 1);
pub const FPLUS: S2 = (1, 1);
pub const FMINUS: S2 = (1, -1);

pub fn vadd(u: S2, v: S2) -> S2 {
    (u.0 + v.0, u.1 + v.1)
}
pub fn vsub(u: S2, v: S2) -> S2 {
    (u.0 - v.0, u.1 - v.1)
}
pub fn vneg(u: S2) -> S2 {
    (-u.0, -u.1)
}
pub fn vsmul(t: i64, u: S2) -> S2 {
    (t * u.0, t * u.1)
}

/// Lean `countCost u = |u false| + |u true|`.
pub fn count_cost(u: S2) -> i64 {
    iabs(u.0) + iabs(u.1)
}

/// Lean `countCapacity u = (countCost u)^2`.
pub fn count_capacity(u: S2) -> i64 {
    count_cost(u) * count_cost(u)
}

/// Lean `pairing z u`.
pub fn pairing(z: S2, u: S2) -> i64 {
    z.0 * u.0 + z.1 * u.1
}

/// Lean `ProbeBound z`: both entries within the unit weights.
pub fn probe_bound(z: S2) -> bool {
    iabs(z.0) <= 1 && iabs(z.1) <= 1
}

/// Lean `chsh f g u v`.
pub fn chsh(f: S2, g: S2, u: S2, v: S2) -> i64 {
    pairing(f, u) + pairing(f, v) + pairing(g, u) - pairing(g, v)
}

/// Lean `prob4 e a b = 1 + a b e` (numerator over the declared denominator 4).
pub fn prob4(e: i64, a: i64, b: i64) -> i64 {
    1 + a * b * e
}

/// Lean `weightedCount c L u` with the weights `c (unitStage i)` given as a list:
/// the counting cost `sum_i w_i |u_i|` on a declared sector list.
pub fn weighted_count(w: &[i64], u: &[i64]) -> i64 {
    w.iter().zip(u).map(|(wi, ui)| wi * iabs(*ui)).sum()
}

/// Lean `pairingOn L z u`.
pub fn pairing_on(z: &[i64], u: &[i64]) -> i64 {
    z.iter().zip(u).map(|(a, b)| a * b).sum()
}

/// Lean `Independent2 u v`, decided on the bounded range `|a| <= bound`, `0 < b <= bound`.
pub fn independent2_bounded(u: S2, v: S2, bound: i64) -> bool {
    (-bound..=bound).all(|a| {
        (1..=bound).all(|b| b * count_cost(u) <= count_cost(vadd(vsmul(b, u), vsmul(a, v))))
    })
}

/// Lean `nlSwapPair`: a cost-preserving, sign-respecting, non-additive involution.
pub fn nl_swap(u: S2) -> S2 {
    match u {
        (2, 0) => (1, 1),
        (1, 1) => (2, 0),
        (-2, 0) => (-1, -1),
        (-1, -1) => (-2, 0),
        other => other,
    }
}

/// CountingFailure `tbl x y a b` (numerators over the declared denominator 4).
pub fn tbl(x: bool, y: bool, a: bool, b: bool) -> i64 {
    if (a != b) == (x && y) { 2 } else { 0 }
}

/// CountingFailure `corr x y`.
pub fn corr(x: bool, y: bool) -> i64 {
    tbl(x, y, false, false) - tbl(x, y, false, true) - tbl(x, y, true, false) + tbl(x, y, true, true)
}

/// CountingFailure `eI c`, `eII c`: the doubled sector sums of a correlator table.
pub fn sector_sums(c: &dyn Fn(bool, bool) -> i64) -> (i64, i64) {
    (c(false, false) + c(true, false), c(false, true) - c(true, true))
}

/// CountingFailure `ceiling`.
pub fn ceiling(x: bool, y: bool) -> i64 {
    if x && y { -1 } else { 1 }
}

/// The integer 2x2 matrices with entries in `-bound..=bound` that preserve the two-sector
/// counting cost on every vector of the grid `-2..=2` squared
/// (BookkeepingObstruction `cost_preserving_is_signed_permutation`).
pub fn cost_preserving_matrices(bound: i64) -> Vec<[i64; 4]> {
    let mut out = Vec::new();
    for m00 in -bound..=bound {
        for m01 in -bound..=bound {
            for m10 in -bound..=bound {
                for m11 in -bound..=bound {
                    let ok = (-2..=2).all(|a: i64| {
                        (-2..=2).all(|b: i64| {
                            iabs(m00 * a + m01 * b) + iabs(m10 * a + m11 * b) == iabs(a) + iabs(b)
                        })
                    });
                    if ok {
                        out.push([m00, m01, m10, m11]);
                    }
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const B: [bool; 2] = [false, true];

    fn grid(r: i64) -> Vec<S2> {
        (-r..=r).flat_map(|a| (-r..=r).map(move |b| (a, b))).collect()
    }

    #[test]
    fn counting_cost_forced_on_three_sectors() {
        // counting_cost_forced: a cost of the form sum w_i |u_i| is disjoint-support
        // additive, nonnegatively homogeneous and sign-symmetric, and equals the weighted
        // count with weights read off the unit stagings. Checked for weights (1, 2, 3).
        let w = [1i64, 2, 3];
        let c = |u: &[i64]| weighted_count(&w, u);
        assert_eq!([c(&[1, 0, 0]), c(&[0, 1, 0]), c(&[0, 0, 1])], w);
        let vals = [-2i64, -1, 0, 1, 2];
        for a in vals {
            for b in vals {
                for d in vals {
                    let u = [a, b, d];
                    assert_eq!(c(&u), c(&[-a, -b, -d]));
                    for k in 0..=3 {
                        assert_eq!(c(&[k * a, k * b, k * d]), k * c(&u));
                    }
                    // disjoint support: split u into its head and its rest (decompose)
                    assert_eq!(c(&u), c(&[a, 0, 0]) + c(&[0, b, d]));
                    // pairingOn_le_costOn for probes within the weights
                    for z in [[1i64, 2, 3], [-1, 2, -3], [0, -2, 1], [1, 0, 0]] {
                        assert!(pairing_on(&z, &u) <= c(&u));
                    }
                }
            }
        }
    }

    #[test]
    fn pairing_le_count_cost() {
        for z in grid(1) {
            assert!(probe_bound(z));
            for u in grid(4) {
                assert!(pairing(z, u) <= count_cost(u));
            }
        }
    }

    #[test]
    fn account_reaches_four() {
        // countCost_*, pr_correlators, pr_account_reaches_four, basis_defect_four,
        // comparison_changes_total.
        assert_eq!((count_cost(E1), count_cost(E2), count_cost(FPLUS), count_cost(FMINUS)), (1, 1, 2, 2));
        assert!(probe_bound(FPLUS) && probe_bound(FMINUS));
        assert_eq!(
            (pairing(FPLUS, E1), pairing(FMINUS, E1), pairing(FPLUS, E2), pairing(FMINUS, E2)),
            (1, 1, 1, -1)
        );
        assert_eq!(chsh(FPLUS, FMINUS, E1, E2), 4);
        assert_eq!(
            count_capacity(vadd(E1, E2)) + count_capacity(vsub(E1, E2))
                - 2 * (count_capacity(E1) + count_capacity(E2)),
            4
        );
        assert_eq!(count_cost(E1) + count_cost(E2), 2);
        assert_eq!(count_cost(vadd(E1, E2)) + count_cost(vsub(E1, E2)), 4);
        assert_eq!(count_cost(FPLUS) + count_cost(FMINUS), 4);
        assert_eq!(count_cost(vadd(FPLUS, FMINUS)) + count_cost(vsub(FPLUS, FMINUS)), 4);
    }

    #[test]
    fn prob4_tables() {
        // prob4_normalized, prob4_marginal_left/right, prob4_nonneg.
        for e in -3i64..=3 {
            assert_eq!(prob4(e, 1, 1) + prob4(e, 1, -1) + prob4(e, -1, 1) + prob4(e, -1, -1), 4);
            for a in [1i64, -1] {
                assert_eq!(prob4(e, a, 1) + prob4(e, a, -1), 2);
                assert_eq!(prob4(e, 1, a) + prob4(e, -1, a), 2);
                for b in [1i64, -1] {
                    if iabs(e) <= 1 {
                        assert!(prob4(e, a, b) >= 0);
                    }
                }
            }
        }
    }

    #[test]
    fn doubling() {
        for u in grid(4) {
            assert_eq!(count_cost(vsmul(2, u)), 2 * count_cost(u));
            assert_eq!(count_capacity(vsmul(2, u)), 4 * count_capacity(u));
        }
    }

    #[test]
    fn one_way_independence() {
        // DER-78 / e1_independent_of_fminus, fminus_not_independent_of_e1,
        // independent_of_probe, independence_not_symmetric.
        assert!(independent2_bounded(E1, FMINUS, 12));
        assert!(!independent2_bounded(FMINUS, E1, 12));
        // the failing instance a = -1, b = 1
        assert!(count_cost(vadd(vsmul(1, FMINUS), vsmul(-1, E1))) < count_cost(FMINUS));
        for p in -12i64..=12 {
            for q in 1i64..=12 {
                assert!(q * count_cost(E1) <= iabs(q + p) + iabs(p));
            }
        }
    }

    #[test]
    fn certificates() {
        // e1_certificate_family: every probe (1, s), |s| <= 1 reads e1 at full cost.
        for s in -1i64..=1 {
            assert!(probe_bound((1, s)));
            assert_eq!(pairing((1, s), E1), count_cost(E1));
        }
        // fminus_certificate_unique: among bounded probes only fminus reads fminus at full cost.
        let full: Vec<S2> =
            grid(1).into_iter().filter(|z| pairing(*z, FMINUS) == count_cost(FMINUS)).collect();
        assert_eq!(full, vec![FMINUS]);
    }

    #[test]
    fn nonneg_cone() {
        // nonneg_pairs_self_dual and nonneg_pair_splits (Core and BookkeepingObstruction).
        let nn = |y: S2| y.0 >= 0 && y.1 >= 0;
        for y in grid(3) {
            let dual = grid(3).into_iter().filter(|x| nn(*x)).all(|x| pairing(x, y) >= 0);
            assert_eq!(dual, nn(y));
            if nn(y) {
                let (h, t) = ((y.0, 0), (0, y.1));
                assert!(nn(h) && nn(t));
                assert_eq!(vadd(h, t), y);
                assert_eq!(pairing(h, t), 0);
            }
        }
    }

    #[test]
    fn signed_permutations_only() {
        // DER-81 cost_preserving_is_signed_permutation / Core
        // signed_permutation_of_counting_invariant: exactly the 8 signed permutations.
        let found = cost_preserving_matrices(3);
        assert_eq!(found.len(), 8);
        for m in &found {
            let diag = iabs(m[0]) == 1 && m[1] == 0 && m[2] == 0 && iabs(m[3]) == 1;
            let anti = m[0] == 0 && iabs(m[1]) == 1 && iabs(m[2]) == 1 && m[3] == 0;
            assert!(diag || anti);
        }
        // no such map sends e1 to fplus (Bridge no_counting_symmetry_mixes_sectors)
        assert!(found.iter().all(|m| (m[0], m[2]) != FPLUS));
    }

    #[test]
    fn nl_swap_fixtures() {
        // nlSwap_involutive, nlSwap_vneg, nlSwap_countCost, nlSwap_not_additive,
        // nlSwap_changes_counting_readout.
        for u in grid(3) {
            assert_eq!(nl_swap(nl_swap(u)), u);
            assert_eq!(nl_swap(vneg(u)), vneg(nl_swap(u)));
            assert_eq!(count_cost(nl_swap(u)), count_cost(u));
        }
        assert_eq!((nl_swap(E1), nl_swap(E2)), (E1, E2));
        let two = vadd(E1, E1);
        assert_ne!(nl_swap(two), vadd(nl_swap(E1), nl_swap(E1)));
        assert_eq!((iabs(two.0), iabs(two.1), count_cost(two)), (2, 0, 2));
        let sw = nl_swap(two);
        assert_eq!((iabs(sw.0), iabs(sw.1), count_cost(sw)), (1, 1, 2));
    }

    #[test]
    fn third_order_sum() {
        // iabs_third_order_sum_zero on nonnegative values.
        for x in 0i64..=4 {
            for y in 0i64..=4 {
                for z in 0i64..=4 {
                    assert_eq!(
                        iabs(x + y + z) - iabs(x + y) - iabs(x + z) - iabs(y + z) + iabs(x) + iabs(y) + iabs(z),
                        0
                    );
                }
            }
        }
    }

    #[test]
    fn ceiling_four_table() {
        // DER-77: tbl_nonneg, tbl_normalised, marginal_first, marginal_second,
        // readout_reaches_four (16 over the denominator 4), counting_defect_two_sector.
        for x in B {
            for y in B {
                let mut total = 0;
                for a in B {
                    assert_eq!(tbl(x, y, a, false) + tbl(x, y, a, true), 2);
                    assert_eq!(tbl(x, y, false, a) + tbl(x, y, true, a), 2);
                    for b in B {
                        assert!(tbl(x, y, a, b) >= 0);
                        total += tbl(x, y, a, b);
                    }
                }
                assert_eq!(total, 4);
            }
        }
        assert_eq!(corr(false, false) + corr(false, true) + corr(true, false) - corr(true, true), 16);
        // corr / 4 is the ceiling table
        for x in B {
            for y in B {
                assert_eq!(corr(x, y), 4 * ceiling(x, y));
            }
        }
    }

    #[test]
    fn capacity_violation_and_bound() {
        // DER-79: ceiling_table_violates_capacity (8), all_agree_table_respects_capacity (4),
        // two_point_sq_identity, sum_sq_le_two_mul, readout_sq_le_eight.
        let (x, y) = sector_sums(&ceiling);
        assert_eq!(x * x + y * y, 8);
        let (x, y) = sector_sums(&|_, _| 1);
        assert_eq!(x * x + y * y, 4);
        for a in -6i64..=6 {
            for b in -6i64..=6 {
                assert_eq!((a + b) * (a + b) + (a - b) * (a - b), 2 * (a * a + b * b));
                assert!((a + b) * (a + b) <= 2 * (a * a + b * b));
                if a * a + b * b <= 4 {
                    assert!((a + b) * (a + b) <= 8);
                }
            }
        }
    }
}
