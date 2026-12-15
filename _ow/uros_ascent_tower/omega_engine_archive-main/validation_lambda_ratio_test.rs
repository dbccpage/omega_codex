use crate::obstruction_engine::types::power_series::PowerSeriesInput;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RatioTestAdmissibilityViolation {
    /// Sequence has fewer than 2 coefficients — ratio test undefined.
    InsufficientCoefficients,
    /// All coefficients are zero — ratio test indeterminate.
    AllZeroCoefficients,
}

/// Explicit validator for RatioTestLambda structural admissibility.
///
/// Checks that the input power series has enough non-zero data
/// for a meaningful ratio test computation.
pub fn validate_ratio_test_structural_admissibility(
    input: &PowerSeriesInput,
) -> Result<(), RatioTestAdmissibilityViolation> {
    (input.coefficients.len() >= 2)
        .then_some(())
        .ok_or(RatioTestAdmissibilityViolation::InsufficientCoefficients)?;

    input
        .coefficients
        .iter()
        .any(|c| c.abs() > f64::EPSILON)
        .then_some(())
        .ok_or(RatioTestAdmissibilityViolation::AllZeroCoefficients)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_input_passes() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 0.5, 0.25],
        };
        assert!(validate_ratio_test_structural_admissibility(&input).is_ok());
    }

    #[test]
    fn rejects_single_coefficient() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0],
        };
        assert_eq!(
            validate_ratio_test_structural_admissibility(&input),
            Err(RatioTestAdmissibilityViolation::InsufficientCoefficients)
        );
    }

    #[test]
    fn rejects_all_zeros() {
        let input = PowerSeriesInput {
            coefficients: vec![0.0, 0.0, 0.0],
        };
        assert_eq!(
            validate_ratio_test_structural_admissibility(&input),
            Err(RatioTestAdmissibilityViolation::AllZeroCoefficients)
        );
    }
}
