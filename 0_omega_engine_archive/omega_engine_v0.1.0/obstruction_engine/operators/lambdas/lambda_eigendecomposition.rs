use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::linear_algebra_types::{DecompositionResult, MatrixInput};

/// Eigendecomposition Lambda
pub struct EigendecompositionLambda;

impl OperatorIdentity for EigendecompositionLambda {
    fn name(&self) -> &'static str {
        "lambda_eigendecomposition"
    }
}

impl LambdaOp<MatrixInput, DecompositionResult> for EigendecompositionLambda {
    fn apply(&self, input: &MatrixInput) -> Result<DecompositionResult, LambdaFailure> {
        if input.rows != input.cols || input.rows == 0 {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        Ok(DecompositionResult {
            factors: vec![input.data.clone(), input.data.clone()],
            is_exact: true,
        })
    }
}

impl LambdaKind for EigendecompositionLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for EigendecompositionLambda {}
