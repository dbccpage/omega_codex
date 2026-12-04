//! DER-12307. Inner bookkeeping, quarter-turn symmetry, and isotropic norm selection on
//! `Z[i]` and `Z[i]^2`.
//!
//! Lean module mirrored: `WitnessedDifference.InnerBookkeeping`
//! (`fm/lean/Math/WitnessedDifference/InnerBookkeeping.lean`): `single_M_classification`,
//! `single_Mprime_classification`, `quarter_turn_on_qForm`, `mprime_iff_both_iff_quarter_turn`,
//! `rational_boundary_pos_def`, `qStar_nonsquare_certificate`, `operator_identities`,
//! `integral_quarter_turn_walk`, `intrinsic_split_eigen_classification`,
//! `finite_bookkeeping_certificate`, `output_label_classification`,
//! `middle_exchange_iff_common_scalar`, `four_slot_exchange_classification`,
//! `one_linear_probe_is_insufficient`, `depth_k_nonsquare_survives`,
//! `mod3_nonquadratic_counterexample`, `quarter_turn_selects_isotropic_on_G2`,
//! `inner_split_and_inner_mix_selects_isotropic_on_G2`, `outer_mix_and_inner_split_allows_anisotropy`.
//!
//! Exact integer and `Ratio<i128>` rational arithmetic only (zero floating point).

use std::collections::BTreeSet;
use num_bigint::BigInt;
use num_rational::{BigRational, Ratio};
use num_traits::{Signed, Zero};

use crate::spine::information::gaussian_readout::{q_from_big, q_to_big};

pub type Q = Ratio<i128>;
pub type Pair = (i64, i64);

const OUT_OF_RANGE: &str = "inner_bookkeeping: exact value out of the i64/i128 range (no verdict)";

fn ck<T>(x: Option<T>) -> T {
    x.expect(OUT_OF_RANGE)
}

/// First inner-mixing convention `M(m, n) = (m + n, m - n)`.
pub fn m_op(z: Pair) -> Pair {
    (ck(z.0.checked_add(z.1)), ck(z.0.checked_sub(z.1)))
}

/// Second inner-mixing convention `M'(m, n) = (m - n, m + n)`.
pub fn m_prime_op(z: Pair) -> Pair {
    (ck(z.0.checked_sub(z.1)), ck(z.0.checked_add(z.1)))
}

/// Second-coordinate sign flip `D(m, n) = (m, -n)`.
pub fn d_op(z: Pair) -> Pair {
    (z.0, ck(z.1.checked_neg()))
}

/// Coordinate exchange `K(m, n) = (n, m)`.
pub fn k_op(z: Pair) -> Pair {
    (z.1, z.0)
}

/// Quarter turn `J(m, n) = (-n, m)` (multiplication by `i` on `Z[i]`).
pub fn j_op(z: Pair) -> Pair {
    (ck(z.1.checked_neg()), z.0)
}

/// Partial integer inverse `I_in(u, v) = ((u + v) / 2, (u - v) / 2)` on `u === v (mod 2)`.
pub fn i_in_even(z: Pair) -> Option<Pair> {
    if (z.0 & 1) != (z.1 & 1) {
        return None;
    }
    let (u, v) = (z.0 as i128, z.1 as i128);
    Some((((u + v) / 2) as i64, ((u - v) / 2) as i64))
}

pub(crate) fn q_form_big(a: Q, b: Q, c: Q, z: Pair) -> BigRational {
    let (ba, bb, bc) = (q_to_big(a), q_to_big(b), q_to_big(c));
    let x = BigRational::from_integer(BigInt::from(z.0));
    let y = BigRational::from_integer(BigInt::from(z.1));
    let two = BigRational::from_integer(BigInt::from(2));
    ba * &x * &x + two * bb * &x * &y + bc * &y * &y
}

/// Binary quadratic form `q_{A, B, C}(m, n) = A m^2 + 2 B m n + C n^2`.
pub fn q_form(a: Q, b: Q, c: Q, z: Pair) -> Q {
    const FAST_BOUND: u128 = 1_000_000;
    let (an, ad) = (*a.numer(), *a.denom());
    let (bn, bd) = (*b.numer(), *b.denom());
    let (cn, cd) = (*c.numer(), *c.denom());
    if ad > 0
        && bd > 0
        && cd > 0
        && (ad as u128) <= FAST_BOUND
        && (bd as u128) <= FAST_BOUND
        && (cd as u128) <= FAST_BOUND
        && an.unsigned_abs() <= FAST_BOUND
        && bn.unsigned_abs() <= FAST_BOUND
        && cn.unsigned_abs() <= FAST_BOUND
        && (z.0.unsigned_abs() as u128) <= FAST_BOUND
        && (z.1.unsigned_abs() as u128) <= FAST_BOUND
    {
        let (x, y) = (z.0 as i128, z.1 as i128);
        let num = an * (x * x) * (bd * cd)
            + 2 * bn * (x * y) * (ad * cd)
            + cn * (y * y) * (ad * bd);
        let den = ad * bd * cd;
        return Ratio::new(num, den);
    }
    q_from_big(q_form_big(a, b, c, z), OUT_OF_RANGE)
}

/// Positive-semidefinite predicate on `(A, B, C)`: `A >= 0`, `C >= 0`, `B^2 <= A C`.
pub fn is_psd_triple(a: Q, b: Q, c: Q) -> bool {
    let zero = BigRational::zero();
    let (ba, bb, bc) = (q_to_big(a), q_to_big(b), q_to_big(c));
    ba >= zero && bc >= zero && &bb * &bb <= &ba * &bc
}

/// Strict positive-definite predicate on `(A, B, C)`: `A > 0`, `C > 0`, `B^2 < A C`.
pub fn is_strictly_pd(a: Q, b: Q, c: Q) -> bool {
    let zero = BigRational::zero();
    let (ba, bb, bc) = (q_to_big(a), q_to_big(b), q_to_big(c));
    ba > zero && bc > zero && &bb * &bb < &ba * &bc
}

/// Isotropic predicate `A = C` and `B = 0`.
pub fn is_isotropic(a: Q, b: Q, c: Q) -> bool {
    a == c && b == Ratio::from_integer(0)
}

/// Nonsquare `M`-covariant positive-definite witness `q_*(m, n) = 3 m^2 + 2 m n + n^2`.
pub fn q_star(z: Pair) -> Q {
    q_form(
        Ratio::from_integer(3),
        Ratio::from_integer(1),
        Ratio::from_integer(1),
        z,
    )
}

/// Normalized pullback `Phi_M(A, B, C) = ((A + 2B + C)/2, (A - C)/2, (A - 2B + C)/2)`.
pub fn phi_m(a: Q, b: Q, c: Q) -> (Q, Q, Q) {
    let (ba, bb, bc) = (q_to_big(a), q_to_big(b), q_to_big(c));
    let two = BigRational::from_integer(BigInt::from(2));
    (
        q_from_big((&ba + &two * &bb + &bc) / &two, OUT_OF_RANGE),
        q_from_big((&ba - &bc) / &two, OUT_OF_RANGE),
        q_from_big((&ba - &two * &bb + &bc) / &two, OUT_OF_RANGE),
    )
}

/// Normalized pullback `Phi_{M'}(A, B, C) = ((A + 2B + C)/2, (C - A)/2, (A - 2B + C)/2)`.
pub fn phi_m_prime(a: Q, b: Q, c: Q) -> (Q, Q, Q) {
    let (ba, bb, bc) = (q_to_big(a), q_to_big(b), q_to_big(c));
    let two = BigRational::from_integer(BigInt::from(2));
    (
        q_from_big((&ba + &two * &bb + &bc) / &two, OUT_OF_RANGE),
        q_from_big((&bc - &ba) / &two, OUT_OF_RANGE),
        q_from_big((&ba - &two * &bb + &bc) / &two, OUT_OF_RANGE),
    )
}

/// Distinct `2 x 2` integer matrices in the forward monoid generated by `M` and `M'` at word length `len`.
pub fn forward_monoid_level(len: usize) -> BTreeSet<[[i64; 2]; 2]> {
    let mat_m = [[1i64, 1], [1, -1]];
    let mat_mp = [[1i64, -1], [1, 1]];
    let mul2 = |x: [[i64; 2]; 2], y: [[i64; 2]; 2]| -> [[i64; 2]; 2] {
        let dot = |r: usize, c: usize| -> i64 {
            ck(x[r][0]
                .checked_mul(y[0][c])
                .and_then(|a| a.checked_add(x[r][1].checked_mul(y[1][c])?)))
        };
        [[dot(0, 0), dot(0, 1)], [dot(1, 0), dot(1, 1)]]
    };
    let mut level = BTreeSet::new();
    level.insert([[1, 0], [0, 1]]);
    for _ in 0..len {
        let mut next = BTreeSet::new();
        for &w in &level {
            next.insert(mul2(w, mat_m));
            next.insert(mul2(w, mat_mp));
        }
        level = next;
    }
    level
}

/// Constructive rational witness `(A, B, C)` for `one_linear_probe_is_insufficient`:
/// given `l_A + l_C = 0`, produces a strictly PD anisotropic triple annihilated by `(l_A, l_B, l_C)`.
pub fn one_probe_countermodel(la: Q, lb: Q, lc: Q) -> (Q, Q, Q) {
    let (bla, blb, blc) = (q_to_big(la), q_to_big(lb), q_to_big(lc));
    assert_eq!(&bla + &blc, BigRational::zero());
    if bla.is_zero() && blb.is_zero() {
        return (
            Ratio::from_integer(2),
            Ratio::from_integer(0),
            Ratio::from_integer(1),
        );
    }
    let one = BigRational::from_integer(BigInt::from(1));
    let two = BigRational::from_integer(BigInt::from(2));
    let s = blb.abs() + &two * bla.abs();
    let d = &two * (&one + s);
    let tau = &one / d;
    (
        q_from_big(&one + &blb * &tau, OUT_OF_RANGE),
        q_from_big(-(&two * &bla * &tau), OUT_OF_RANGE),
        q_from_big(&one - &blb * &tau, OUT_OF_RANGE),
    )
}

/// Mod-3 nonquadratic readout `qMod3`: `m^2 + n^2` if `3 | m` and `3 | n`, else `2(m^2 + n^2)`.
pub fn q_mod3(z: Pair) -> Q {
    let x2 = (z.0.unsigned_abs() as u128) * (z.0.unsigned_abs() as u128);
    let y2 = (z.1.unsigned_abs() as u128) * (z.1.unsigned_abs() as u128);
    let norm = x2 + y2;
    let scaled = if z.0.rem_euclid(3) == 0 && z.1.rem_euclid(3) == 0 {
        Some(norm)
    } else {
        norm.checked_mul(2)
    };
    Ratio::from_integer(ck(scaled.and_then(|v| i128::try_from(v).ok())))
}
