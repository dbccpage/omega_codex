use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::contracts::traits::operator_identity::{
    OperatorIdentity, ReducerKind, ReducerLaw, InvariantId, ReductionMeasureId,
};
use crate::obstruction_engine::contracts::traits::operator::ReducerOp;
use crate::obstruction_engine::types::power_series::PowerSeriesInput;

/// Series Truncate Reducer (L001)
///
/// Truncates a power series to its first N terms — the canonical Taylor
/// polynomial approximation. Idempotent: truncating an already-truncated
/// series yields the same result.
///
/// ## Endomorphism: `PowerSeriesInput → PowerSeriesInput`
///
/// - Dimension-reducing: removes higher-order terms
/// - Idempotent: `r(r(x)) = r(x)`
/// - Φ-reducing: strictly deflates structural complexity
pub struct SeriesTruncateReducer {
    pub max_terms: usize,
}

impl OperatorIdentity for SeriesTruncateReducer {
    fn name(&self) -> &'static str {
        "reducer_series_truncate"
    }
}

impl ReducerOp<PowerSeriesInput> for SeriesTruncateReducer {
    fn apply(&self, input: &PowerSeriesInput) -> Result<PowerSeriesInput, ReducerFailure> {
        (self.max_terms > 0).then_some(()).ok_or(
            ReducerFailure::ReductionUndefined {
                reason: "Max terms must be positive",
            },
        )?;

        let truncated_len = input.coefficients.len().min(self.max_terms);
        Ok(PowerSeriesInput {
            coefficients: input.coefficients[..truncated_len].to_vec(),
        })
    }

    fn law(&self) -> &'static ReducerLaw {
        static LAW: ReducerLaw = ReducerLaw {
            reduction_measure: ReductionMeasureId("Polynomial_Degree"),
            preserved_invariants: &[InvariantId("Taylor_Expansion_Validity")],
            canonical_form: None,
        };
        &LAW
    }
}

impl ReducerKind for SeriesTruncateReducer {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn truncate_reduces_length() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 0.5, 0.25, 0.125, 0.0625],
        };
        let op = SeriesTruncateReducer { max_terms: 3 };
        let result = op.apply(&input).expect("Truncation must succeed");
        assert_eq!(result.coefficients, vec![1.0, 0.5, 0.25]);
    }

    #[test]
    fn idempotent() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 2.0, 3.0, 4.0, 5.0],
        };
        let op = SeriesTruncateReducer { max_terms: 3 };
        let run1 = op.apply(&input).unwrap();
        let run2 = op.apply(&run1).unwrap();
        assert_eq!(run1, run2, "Reducer must be idempotent");
    }

    #[test]
    fn rejects_zero_max_terms() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 2.0],
        };
        let op = SeriesTruncateReducer { max_terms: 0 };
        assert!(op.apply(&input).is_err(), "Must reject zero max_terms");
    }

    #[test]
    fn noop_when_already_short() {
        let input = PowerSeriesInput {
            coefficients: vec![1.0, 2.0],
        };
        let op = SeriesTruncateReducer { max_terms: 10 };
        let result = op.apply(&input).unwrap();
        assert_eq!(result.coefficients, vec![1.0, 2.0], "Must not expand");
    }
}
