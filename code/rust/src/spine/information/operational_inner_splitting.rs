//! DER-12308. Operational inner-slot splitting without complex multiplication, five-way
//! equivalence of non-complex record terms, upstream non-derivation (`OWE-10300`, `OWE-14`,
//! `OWE-15`), and phase-coupled mixing orientation check.
//!
//! Lean module mirrored: `WitnessedDifference.OperationalInnerSplitting`
//! (`lean4/WitnessedDifference/OperationalInnerSplitting.lean`):
//! `inner_disjoint_additive_iff_split`, `der11040_full_incompatible_with_outer_mixing`,
//! `par1_unit_split_polar_identity`, `rat_archimedean_linear_escape`,
//! `qForm_probeIndep_iff_bilin_zero`, `qForm_reciprocal`, `five_way_operational_equivalence`,
//! `qStar_upstream_countermodel`, `inner_disjoint_and_inner_swap_selects_isotropic`,
//! `inner_swap_alone_allows_nonsquare`, `phase_mix_selects_isotropic`,
//! `phase_mix_distinguishes_orientation`.
//!
//! Exact integer and `Ratio<i128>` rational arithmetic only (zero floating point).

use num_rational::Ratio;
use num_traits::Signed;

use crate::spine::information::inner_bookkeeping::{d_op, j_op, k_op, Pair, Q, q_form};

pub type State2 = (Pair, Pair);

/// Componentwise addition on `Z^2`.
pub fn add_pair(u: Pair, v: Pair) -> Pair {
    (u.0 + v.0, u.1 + v.1)
}

/// Componentwise subtraction on `Z^2`.
pub fn sub_pair(u: Pair, v: Pair) -> Pair {
    (u.0 - v.0, u.1 - v.1)
}

/// Integer scalar multiplication on `Z^2`.
pub fn smul_pair(r: i64, u: Pair) -> Pair {
    (r * u.0, r * u.1)
}

/// Slot-disjoint predicate (`DER-11040` support disjointness on `Z^2`).
pub fn slot_disjoint(x: Pair, y: Pair) -> bool {
    (x.0 == 0 || y.0 == 0) && (x.1 == 0 || y.1 == 0)
}

/// `TwoMoves` polarized pairing `polar_q(u, v) = q(u + v) - q(u - v)` for `qForm A B C`.
pub fn polar_pair_qform(a: Q, b: Q, c: Q, u: Pair, v: Pair) -> Q {
    q_form(a, b, c, add_pair(u, v)) - q_form(a, b, c, sub_pair(u, v))
}

/// Symmetric bilinear form `A u1 v1 + B (u1 v2 + u2 v1) + C u2 v2`.
pub fn q_bilin(a: Q, b: Q, c: Q, u: Pair, v: Pair) -> Q {
    let u1 = Ratio::from_integer(u.0 as i128);
    let u2 = Ratio::from_integer(u.1 as i128);
    let v1 = Ratio::from_integer(v.0 as i128);
    let v2 = Ratio::from_integer(v.1 as i128);
    a * u1 * v1 + b * (u1 * v2 + u2 * v1) + c * u2 * v2
}

/// Constructive Archimedean escape witness `(p, r)` with `r > 0` and `p in {-1, 1}`
/// such that `2 r p beta + p^2 gamma < 0` whenever `beta != 0`.
pub fn archimedean_escape_witness(beta: Q, gamma: Q) -> Option<(i64, i64)> {
    let zero = Ratio::from_integer(0);
    if beta == zero {
        return None;
    }
    let bd = *beta.denom() as i64;
    let gn_abs = gamma.numer().abs() as i64;
    let r = (gn_abs + 1) * bd;
    let p = if beta.is_positive() { -1 } else { 1 };
    Some((p, r))
}

/// Bounded check of `ProbeIndep` on `p in -bound..=bound`, `r in 1..=bound`.
pub fn probe_indep_on_box(a: Q, b: Q, c: Q, u: Pair, v: Pair, bound: i64) -> bool {
    let qu = q_form(a, b, c, u);
    for r in 1..=bound {
        let rr = Ratio::from_integer((r * r) as i128);
        for p in -bound..=bound {
            let comb = add_pair(smul_pair(r, u), smul_pair(p, v));
            if rr * qu > q_form(a, b, c, comb) {
                return false;
            }
        }
    }
    true
}

/// Check `SlotSignFlip` (`q(D z) == q(z)`) across `[-bound, bound]^2`.
pub fn slot_sign_flip_on_box(a: Q, b: Q, c: Q, bound: i64) -> bool {
    for x in -bound..=bound {
        for y in -bound..=bound {
            let z = (x, y);
            if q_form(a, b, c, d_op(z)) != q_form(a, b, c, z) {
                return false;
            }
        }
    }
    true
}

/// Check `InnerSwap` (`q(K z) == q(z)`) across `[-bound, bound]^2`.
pub fn inner_swap_on_box(a: Q, b: Q, c: Q, bound: i64) -> bool {
    for x in -bound..=bound {
        for y in -bound..=bound {
            let z = (x, y);
            if q_form(a, b, c, k_op(z)) != q_form(a, b, c, z) {
                return false;
            }
        }
    }
    true
}

/// Real two-sector Hadamard mixing `m(a, b) = (a + b, a - b)`.
pub fn mix_real(s: State2) -> State2 {
    (add_pair(s.0, s.1), sub_pair(s.0, s.1))
}

/// Positive-orientation phase-coupled two-sector mixing `M_J(a, b) = (a + J b, a - J b)`.
pub fn mix_phase_pos(s: State2) -> State2 {
    let jb = j_op(s.1);
    (add_pair(s.0, jb), sub_pair(s.0, jb))
}

/// Negative-orientation phase-coupled two-sector mixing `M_{-J}(a, b) = (a - J b, a + J b)`.
pub fn mix_phase_neg(s: State2) -> State2 {
    let jb = j_op(s.1);
    (sub_pair(s.0, jb), add_pair(s.0, jb))
}

/// Squared Euclidean / Gaussian modulus `m^2 + n^2` on `Z^2`.
pub fn norm_sq_pair(z: Pair) -> i64 {
    z.0 * z.0 + z.1 * z.1
}
