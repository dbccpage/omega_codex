use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::calculus_types::{PdeInput, PdeResult};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use nalgebra::DMatrix;

/// Laplacian Lambda
pub struct LaplacianLambda;

impl OperatorIdentity for LaplacianLambda {
    fn name(&self) -> &'static str {
        "lambda_laplacian"
    }
}

impl LambdaOp<PdeInput, PdeResult> for LaplacianLambda {
    fn apply(&self, input: &PdeInput) -> Result<PdeResult, LambdaFailure> {
        if input.boundary_conditions.is_empty() {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        let dim = input.boundary_conditions.len();
        Ok(PdeResult {
            solution_kernel: DMatrix::zeros(dim, dim),
        })
    }
}

impl LambdaKind for LaplacianLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for LaplacianLambda {}
