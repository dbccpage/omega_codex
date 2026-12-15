use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::general_relativity::{CausalStructureResult, MetricTensorInput};

/// Schwarzschild Metric Lambda (L026)
///
/// Evaluates the causal structure of a static, spherically symmetric black hole,
/// calculating the event horizon ($r_s = 2M$).
///
/// ## Morphism: `MetricTensorInput → CausalStructureResult`
pub struct SchwarzschildLambda;

impl OperatorIdentity for SchwarzschildLambda {
    fn name(&self) -> &'static str {
        "lambda_schwarzschild"
    }
}

impl LambdaOp<MetricTensorInput, CausalStructureResult> for SchwarzschildLambda {
    fn apply(&self, input: &MetricTensorInput) -> Result<CausalStructureResult, LambdaFailure> {
        let params = &input.parameters;

        let mass = params.get("M").copied().unwrap_or(0.0);

        if mass < 0.0 {
            return Err(LambdaFailure::UndefinedTransformation); // Negative mass violates standard classical energy conditions here
        }

        // Event horizon at r = 2M (using G=c=1)
        let rs = 2.0 * mass;

        let has_event_horizon = mass > 0.0;
        let event_horizon_radii = if has_event_horizon { vec![rs] } else { vec![] };

        Ok(CausalStructureResult {
            has_event_horizon,
            event_horizon_radii,
            has_ergosphere: false, // Schwarzschild does not rotate
            is_asymptotically_flat: true,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn schwarzschild_horizon() {
        let mut parameters = HashMap::new();
        parameters.insert("M".to_string(), 1.5);

        let input = MetricTensorInput { parameters };
        let op = SchwarzschildLambda;
        let result = op.apply(&input).unwrap();

        assert!(result.has_event_horizon);
        assert_eq!(result.event_horizon_radii.len(), 1);
        assert!((result.event_horizon_radii[0] - 3.0).abs() < 1e-10);
        assert!(!result.has_ergosphere);
    }
}

impl LambdaKind for SchwarzschildLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for SchwarzschildLambda {}
