use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::contracts::traits::operator::{OperatorIdentity, TransformOp};
use crate::obstruction_engine::types::power_series::PowerSeriesInput;

/// Series Shift Transform (L001)
///
/// Shifts a power series by index k: `{a_0, a_1, ...}` → `{a_k, a_{k+1}, ...}`.
/// This is the `x^{-k}` rescaling — a pure reindexing automorphism.
///
/// ## Endomorphism: `PowerSeriesInput → PowerSeriesInput`
///
/// - Dimension-preserving: same type in, same type out
/// - Invertible (for non-truncating shifts within bounds)
/// - Φ-neutral: no obstruction change
pub struct SeriesShiftTransform {
    pub shift: usize,
}

impl OperatorIdentity for SeriesShiftTransform {
    fn name(&self) -> &'static str {
        "transform_series_shift"
    }
}

impl TransformOp<PowerSeriesInput> for SeriesShiftTransform {
    fn apply(&self, input: &PowerSeriesInput) -> Result<PowerSeriesInput, TransformFailure> {
        // Guard: shift must not exceed sequence length
        (self.shift < input.coefficients.len())
            .then_some(())
            .ok_or(TransformFailure::UndefinedTransformation)?;

        Ok(PowerSeriesInput {
            coefficients: input.coefficients[self.shift..].to_vec(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shift_geometric_series() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 0.5, 0.25, 0.125, 0.0625],
        };
        let op = SeriesShiftTransform { shift: 2 };
        let result = op.apply(&input).expect("Shift within bounds must succeed");
        assert_eq!(result.coefficients, vec![0.25, 0.125, 0.0625]);
    }

    #[test]
    fn deterministic() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 2.0, 3.0],
        };
        let op = SeriesShiftTransform { shift: 1 };
        let r1 = op.apply(&input).unwrap();
        let r2 = op.apply(&input).unwrap();
        assert_eq!(r1, r2, "Transform must be deterministic");
    }

    #[test]
    fn rejects_shift_exceeding_length() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 2.0],
        };
        let op = SeriesShiftTransform { shift: 5 };
        assert!(op.apply(&input).is_err(), "Must reject shift > length");
    }
}
