//! Chapter 4: the filled triangle K3 with cochain (1, 1, 0) solved by the exact
//! quotient LP, its dual circulation, path discrepancy, and a two-value comparison.
//!
//! Port of `ch04_cochains_quotients.py` (reconstructed from the Python).
//! `verify_growth_monotonicity` only compares two supplied values; it attaches no cell.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use num_traits::{One, Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::cochains::FiniteComplex;
use crate::wdp::core_types::{mismatch, rint, Outcome, Rat, Value};
use crate::wdp::obstruction::compute_obstruction_signature;

/// Certificates for K3 with delta = (1, 1, 0).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilledTriangleResult {
    pub phi1: Rat,
    pub gamma2: Rat,
    pub d1_norm: Rat,
    /// Gamma2 / Phi1, or 0 when Phi1 = 0.
    pub r_cl: Rat,
    pub dual_circulation: Vec<Rat>,
    pub potential: Vec<Rat>,
}

/// The oriented filled triangle on vertices 0, 1, 2 with edges (0,1), (1,2), (0,2).
pub fn filled_triangle() -> FiniteComplex {
    FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (0, 2)]).with_faces(vec![(0, 1, 2)])
}

/// Solves the K3 certificate through `compute_obstruction_signature`.
pub fn solve_triangle_circulation_certificate() -> Outcome<FilledTriangleResult> {
    let delta = vec![rint(1), rint(1), rint(0)];
    let sig = compute_obstruction_signature(&filled_triangle(), &delta, None)?;
    Ok(FilledTriangleResult {
        phi1: sig.certificate.value.clone(),
        gamma2: sig.gamma2,
        d1_norm: sig.d1_opnorm,
        r_cl: sig.closure_ratio.unwrap_or_else(Rat::zero),
        dual_circulation: sig.certificate.dual.clone(),
        potential: sig.certificate.potential.clone(),
    })
}

/// Sum of `field` along path 1 minus along path 2 (missing edges count 0).
pub fn compute_path_discrepancy(
    path1_edges: &[(i64, i64)],
    path2_edges: &[(i64, i64)],
    field: &BTreeMap<(i64, i64), Rat>,
) -> Rat {
    let sum = |p: &[(i64, i64)]| {
        p.iter()
            .fold(Rat::zero(), |acc, e| acc + field.get(e).cloned().unwrap_or_else(Rat::zero))
    };
    sum(path1_edges) - sum(path2_edges)
}

/// `after_phi1 >= before_phi1`.
pub fn verify_growth_monotonicity(before_phi1: &Rat, after_phi1: &Rat) -> bool {
    after_phi1 >= before_phi1
}

/// Solves K3 and re-checks the dual: divergence-free, |y_e| <= 1, zero gap.
pub fn evaluate_ch04() -> Outcome<ChapterReport> {
    let cert = solve_triangle_circulation_certificate()?;
    let y = &cert.dual_circulation;
    let div0 = -&y[0] - &y[2];
    let div1 = &y[0] - &y[1];
    let div2 = &y[1] + &y[2];
    if !(div0.is_zero() && div1.is_zero() && div2.is_zero()) {
        return Err(mismatch(
            "Dual circulation does not satisfy divergence-free condition",
        ));
    }
    if y.iter().any(|v| v.abs() > Rat::one()) {
        return Err(mismatch("Dual circulation violates infinity norm unit bound"));
    }
    let delta = [rint(1), rint(1), rint(0)];
    let dual_value = y.iter().zip(&delta).fold(Rat::zero(), |a, (yv, d)| a + yv * d);
    if dual_value != cert.phi1 {
        return Err(mismatch(format!(
            "Duality gap non-zero: dual {dual_value} != primal {}",
            cert.phi1
        )));
    }
    Ok(report([
        ("chapter", Value::from(4i64)),
        ("phi1_quotient_norm", Value::from(cert.phi1)),
        ("gamma2_closure_charge", Value::from(cert.gamma2)),
        ("dual_divergence_free", Value::from(true)),
        ("zero_duality_gap", Value::from(true)),
    ]))
}
