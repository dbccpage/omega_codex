use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::general_relativity::{CausalStructureResult, MetricTensorInput};

/// Kerr Metric Lambda (L026)
///
/// Evaluates the causal structure of a rotating black hole,
/// calculating the inner and outer event horizons ($r_\pm = M \pm \sqrt{M^2 - a^2}$)
/// and identifying the presence of an ergosphere.
///
/// ## Morphism: `MetricTensorInput → CausalStructureResult`
pub struct KerrMetricLambda;

impl OperatorIdentity for KerrMetricLambda {
    fn name(&self) -> &'static str {
        "lambda_kerr_metric"
    }
}

impl LambdaOp<MetricTensorInput, CausalStructureResult> for KerrMetricLambda {
    fn apply(&self, input: &MetricTensorInput) -> Result<CausalStructureResult, LambdaFailure> {
        let params = &input.parameters;

        let mass = params.get("M").copied().unwrap_or(0.0);
        let a = params.get("a").copied().unwrap_or(0.0); // Spin parameter a = J/M

        if mass <= 0.0 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let a_sq = a * a;
        let m_sq = mass * mass;

        // Over-extremal Kerr metric (a > M) has no event horizon, resulting in a naked singularity.
        if a_sq > m_sq {
            return Ok(CausalStructureResult {
                has_event_horizon: false,
                event_horizon_radii: vec![],
                has_ergosphere: false, // The concept of ergosphere bounds usually requires an outer horizon to be well-defined in this context
                is_asymptotically_flat: true,
            });
        }

        let root = (m_sq - a_sq).sqrt();
        let r_outer = mass + root;
        let r_inner = mass - root;

        Ok(CausalStructureResult {
            has_event_horizon: true,
            event_horizon_radii: vec![r_outer, r_inner],
            has_ergosphere: a != 0.0,
            is_asymptotically_flat: true,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn kerr_horizons() {
        let mut parameters = HashMap::new();
        parameters.insert("M".to_string(), 5.0);
        parameters.insert("a".to_string(), 3.0);

        let input = MetricTensorInput { parameters };
        let op = KerrMetricLambda;
        let result = op.apply(&input).unwrap();

        assert!(result.has_event_horizon);
        assert_eq!(result.event_horizon_radii.len(), 2);
        // r_pm = 5 +/- sqrt(25 - 9) = 5 +/- 4 => 9 and 1
        assert!((result.event_horizon_radii[0] - 9.0).abs() < 1e-10);
        assert!((result.event_horizon_radii[1] - 1.0).abs() < 1e-10);
        assert!(result.has_ergosphere);
    }

    #[test]
    fn kerr_naked_singularity() {
        let mut parameters = HashMap::new();
        parameters.insert("M".to_string(), 3.0);
        parameters.insert("a".to_string(), 5.0);

        let input = MetricTensorInput { parameters };
        let op = KerrMetricLambda;
        let result = op.apply(&input).unwrap();

        assert!(!result.has_event_horizon);
        assert!(!result.has_ergosphere);
    }
}

impl LambdaKind for KerrMetricLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for KerrMetricLambda {}
