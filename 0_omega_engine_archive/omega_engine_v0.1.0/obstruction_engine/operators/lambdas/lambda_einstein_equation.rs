use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::general_relativity::{
    MetricTensorInput, SpacetimeInvariantResult,
};

/// Einstein Equation Lambda (L026)
///
/// Extracts scalar curvature invariants (Ricci scalar, Kretschmann scalar)
/// from the metric parameters to safely bind the geometry-matter coupling.
///
/// ## Morphism: `MetricTensorInput → SpacetimeInvariantResult`
pub struct EinsteinEquationLambda;

impl OperatorIdentity for EinsteinEquationLambda {
    fn name(&self) -> &'static str {
        "lambda_einstein_equation"
    }
}

impl LambdaOp<MetricTensorInput, SpacetimeInvariantResult> for EinsteinEquationLambda {
    fn apply(&self, input: &MetricTensorInput) -> Result<SpacetimeInvariantResult, LambdaFailure> {
        let params = &input.parameters;

        // In a true symbolic engine, this would compute the tensors (Metric -> Christoffel -> Riemann -> Ricci).
        // Here we extract the parametrically bound scalar invariants.

        let ricci_scalar = params.get("ricci_scalar").copied().unwrap_or(0.0); // e.g., vacuum R = 0

        let kretschmann_scalar = if let Some(k) = params.get("kretschmann_scalar") {
            *k
        } else if let (Some(m), Some(r)) = (params.get("M"), params.get("r")) {
            if *r <= 0.0 {
                return Err(LambdaFailure::UndefinedTransformation);
            }
            // Schwarzschild Kretschmann scalar: K = 48 G^2 M^2 / (c^4 r^6). Using G=c=1.
            48.0 * m * m / r.powi(6)
        } else {
            0.0 // Flat Minkowski K = 0
        };

        Ok(SpacetimeInvariantResult {
            ricci_scalar,
            kretschmann_scalar,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn einstein_schwarzschild_kretschmann() {
        let mut parameters = HashMap::new();
        parameters.insert("M".to_string(), 1.0);
        parameters.insert("r".to_string(), 2.0); // At the horizon

        let input = MetricTensorInput { parameters };
        let op = EinsteinEquationLambda;
        let result = op.apply(&input).unwrap();

        // 48 * 1^2 / 2^6 = 48 / 64 = 0.75
        assert!((result.kretschmann_scalar - 0.75).abs() < 1e-10);
        assert!((result.ricci_scalar - 0.0).abs() < 1e-10);
    }
}

impl LambdaKind for EinsteinEquationLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for EinsteinEquationLambda {}
