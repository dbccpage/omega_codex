//! LGGR C14's supplied-certificate interface over Omega's exact matrix kernel.
//!
//! Reuses RationalMatrix operations and the existing zero-gap verifier. No LP
//! search is performed. The source accepts only nonempty matrices and strictly
//! positive weights; those interface restrictions are retained even though the
//! Lean weak-duality theorem also permits zero weights and empty finite sums.
use super::core_types::RationalMatrix;
use super::dual_certifier::{verify_dual_witness_certificate, DualWitnessCertificate};
use num_rational::BigRational;
use num_traits::{Signed, Zero};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum L1Status {
    OptimalityVerified,
    LowerBoundVerified,
    InvalidCertificate,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct L1Check {
    pub status: L1Status,
    pub lower: Option<BigRational>,
    pub upper: BigRational,
    pub repair_impossible: bool,
}

/// Preserve LGGR's result categories and admission/refusal behavior for supplied
/// D, h, weights, potential and dual. This is a checker, not a witness solver.
pub fn verify_l1(
    d: &[Vec<BigRational>],
    h: &[BigRational],
    w: &[BigRational],
    x: &[BigRational],
    z: &[BigRational],
) -> Result<L1Check, String> {
    if w.iter().any(|v| !v.is_positive()) {
        return Err("weights must be strictly positive".into());
    }
    let n = d.first().map_or(0, Vec::len);
    if d.is_empty() || n == 0 || d.iter().any(|r| r.len() != n) {
        return Err("matrix must be nonempty and rectangular".into());
    }
    let m = d.len();
    if h.len() != m || w.len() != m || z.len() != m || x.len() != n {
        return Err("dimension mismatch".into());
    }
    let matrix = RationalMatrix::from_rows(d.to_vec()).map_err(|e| e.message)?;
    let dx = matrix.matvec(x).map_err(|e| e.message)?;
    let residual: Vec<_> = h.iter().zip(dx).map(|(a, b)| a - b).collect();
    let upper: BigRational = w.iter().zip(&residual).map(|(a, b)| a * b.abs()).sum();
    let lower: BigRational = z.iter().zip(h).map(|(a, b)| a * b).sum();
    let annihilates = matrix
        .transpose()
        .matvec(z)
        .map_err(|e| e.message)?
        .iter()
        .all(Zero::is_zero);
    let bounded = z.iter().zip(w).all(|(a, b)| a.abs() <= *b);
    let valid = annihilates && bounded;
    let status = if valid && lower == upper {
        let certificate = DualWitnessCertificate {
            primal_value: upper.clone(),
            dual_value: lower.clone(),
            duality_gap: BigRational::zero(),
            is_zero_gap: true,
            optimal_gauge_t: x.to_vec(),
            optimal_residual_r: residual,
            dual_witness_y: z.to_vec(),
            weights: w.to_vec(),
            iterations: 0,
            is_cocycle_certified: true,
            is_subgradient_certified: true,
        };
        verify_dual_witness_certificate(&certificate, &matrix, h).map_err(|e| e.message)?;
        L1Status::OptimalityVerified
    } else if valid {
        L1Status::LowerBoundVerified
    } else {
        L1Status::InvalidCertificate
    };
    Ok(L1Check {
        status,
        repair_impossible: valid && lower.is_positive(),
        lower: valid.then_some(lower),
        upper,
    })
}
