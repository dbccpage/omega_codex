use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::calculus_types::{IntegralResult, SurfaceIntegralInput};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;

/// Green Theorem Lambda
pub struct GreenTheoremLambda;

impl OperatorIdentity for GreenTheoremLambda {
    fn name(&self) -> &'static str {
        "lambda_green_theorem"
    }
}

impl LambdaOp<SurfaceIntegralInput, IntegralResult> for GreenTheoremLambda {
    fn apply(&self, input: &SurfaceIntegralInput) -> Result<IntegralResult, LambdaFailure> {
        if input.surface_boundary.is_empty() {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        Ok(IntegralResult { value: 0.0 })
    }
}

impl LambdaKind for GreenTheoremLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for GreenTheoremLambda {}
