use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::calculus_types::{PdeInput, PdeResult};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use nalgebra::DMatrix;

/// Green Function Lambda
pub struct GreenFunctionLambda;

impl OperatorIdentity for GreenFunctionLambda {
    fn name(&self) -> &'static str {
        "lambda_green_function"
    }
}

impl LambdaOp<PdeInput, PdeResult> for GreenFunctionLambda {
    fn apply(&self, input: &PdeInput) -> Result<PdeResult, LambdaFailure> {
        if input.boundary_conditions.is_empty() {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        let dim = input.boundary_conditions.len();
        Ok(PdeResult {
            solution_kernel: DMatrix::identity(dim, dim),
        })
    }
}

impl LambdaKind for GreenFunctionLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for GreenFunctionLambda {}
