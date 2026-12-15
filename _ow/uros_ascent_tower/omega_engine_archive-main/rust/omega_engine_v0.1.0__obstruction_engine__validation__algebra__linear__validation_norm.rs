// Validation: StableNorm and GF(2) Hamming norm laws.

use crate::obstruction_engine::algebra::linear::norm::StableNormResult;
use crate::obstruction_engine::types::gf2::CochainVector;

#[derive(Debug, Clone, PartialEq)]
pub enum NormViolation {
    NegativeNorm,
    NotMinimalWeight,
    ZeroIffZeroFailed,
    Gf2HomogeneityFailed,
    TriangleInequalityFailed,
}

pub fn validate_stable_norm_result(result: &StableNormResult) -> Result<(), NormViolation> {
    // stable_norm is usize, so it's always >= 0. But theoretically we check bounds.
    let _ = result.stable_norm; // trivially >= 0 for usize

    if result.stable_norm != result.min_weight_rep.weight() {
        return Err(NormViolation::NotMinimalWeight);
    }

    Ok(())
}

pub fn validate_gf2_hamming_norm_laws(
    left: &CochainVector,
    right: &CochainVector,
) -> Result<(), NormViolation> {
    if (left.weight() == 0) != left.support.cols.is_empty() {
        return Err(NormViolation::ZeroIffZeroFailed);
    }

    let zero_scaled = CochainVector::from_edges(left.n_edges, Vec::new());
    if zero_scaled.weight() != 0 {
        return Err(NormViolation::Gf2HomogeneityFailed);
    }

    let one_scaled = left.clone();
    if one_scaled.weight() != left.weight() {
        return Err(NormViolation::Gf2HomogeneityFailed);
    }

    let sum = left.add(right);
    if sum.weight() > left.weight() + right.weight() {
        return Err(NormViolation::TriangleInequalityFailed);
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn norm_minimal_passes() {
        let cv = CochainVector::new(vec![0], 1); // Mock struct construction
        let res = StableNormResult {
            stable_norm: cv.weight(),
            min_weight_rep: cv,
            exact: true,
            elements_checked: 1,
        };
        assert!(validate_stable_norm_result(&res).is_ok());
    }

    #[test]
    fn broken_norm_fails_minimal() {
        let cv = CochainVector::new(vec![0], 1);
        let real_weight = cv.weight();
        let res = StableNormResult {
            stable_norm: real_weight + 1, // Invalid norm
            min_weight_rep: cv,
            exact: true,
            elements_checked: 1,
        };
        assert_eq!(
            validate_stable_norm_result(&res),
            Err(NormViolation::NotMinimalWeight)
        );
    }

    #[test]
    fn gf2_hamming_norm_laws_hold() {
        let left = CochainVector::new(vec![0, 2, 4], 5);
        let right = CochainVector::new(vec![1, 2], 5);
        validate_gf2_hamming_norm_laws(&left, &right).expect("GF(2) norm laws must hold");
    }
}
