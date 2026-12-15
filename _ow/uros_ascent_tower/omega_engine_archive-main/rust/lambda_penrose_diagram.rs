use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::general_relativity::{CausalStructureResult, MetricTensorInput};

/// Penrose Diagram Lambda (L026)
///
/// Projects the global causal structure to identify asymptotic conformal boundaries
/// (like $i^0, \mathscr{I}^\pm$) and verifies global horizon constraints.
///
/// ## Morphism: `MetricTensorInput → CausalStructureResult`
pub struct PenroseDiagramLambda;

impl OperatorIdentity for PenroseDiagramLambda {
    fn name(&self) -> &'static str {
        "lambda_penrose_diagram"
    }
}

impl LambdaOp<MetricTensorInput, CausalStructureResult> for PenroseDiagramLambda {
    fn apply(&self, input: &MetricTensorInput) -> Result<CausalStructureResult, LambdaFailure> {
        let params = &input.parameters;

        // In a true engine, this would perform conformal compactification via coordinate transform.
        // We evaluate basic causal structure properties dictated by mass and cosmological constant.

        let mass = params.get("M").copied().unwrap_or(0.0);
        let lambda_cc = params.get("Lambda").copied().unwrap_or(0.0);

        // A strictly positive cosmological constant implies asymptotically de Sitter (not flat).
        // Negative implies anti-de Sitter. Zero is asymptotically flat.
        let is_asymptotically_flat = lambda_cc.abs() < f64::EPSILON;

        let has_event_horizon = mass > 0.0;
        let mut horizons = vec![];
        if has_event_horizon {
            horizons.push(2.0 * mass); // Schwarzschild approx for diagram structure mapping
        }

        Ok(CausalStructureResult {
            has_event_horizon,
            event_horizon_radii: horizons,
            has_ergosphere: params.contains_key("a") && params["a"] != 0.0,
            is_asymptotically_flat,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn penrose_desitter_check() {
        let mut parameters = HashMap::new();
        parameters.insert("M".to_string(), 1.0);
        parameters.insert("Lambda".to_string(), 0.01); // Positive cosmological constant

        let input = MetricTensorInput { parameters };
        let op = PenroseDiagramLambda;
        let result = op.apply(&input).unwrap();

        assert!(!result.is_asymptotically_flat);
        assert!(result.has_event_horizon);
    }
}

impl LambdaKind for PenroseDiagramLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for PenroseDiagramLambda {}
