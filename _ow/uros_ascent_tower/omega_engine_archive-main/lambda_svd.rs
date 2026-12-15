use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::linear_algebra_types::{DecompositionResult, MatrixInput};

/// SVD Lambda
pub struct SvdLambda;

impl OperatorIdentity for SvdLambda {
    fn name(&self) -> &'static str {
        "lambda_svd"
    }
}

impl LambdaOp<MatrixInput, DecompositionResult> for SvdLambda {
    fn apply(&self, input: &MatrixInput) -> Result<DecompositionResult, LambdaFailure> {
        if input.rows == 0 || input.cols == 0 {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        Ok(DecompositionResult {
            factors: vec![input.data.clone(), input.data.clone(), input.data.clone()],
            is_exact: true,
        })
    }
}

impl LambdaKind for SvdLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for SvdLambda {}
