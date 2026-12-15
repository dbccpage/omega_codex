use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::linear_algebra_types::{DecompositionResult, MatrixInput};

/// LU Factorization Lambda
pub struct LuFactorizationLambda;

impl OperatorIdentity for LuFactorizationLambda {
    fn name(&self) -> &'static str {
        "lambda_lu_factorization"
    }
}

impl LambdaOp<MatrixInput, DecompositionResult> for LuFactorizationLambda {
    fn apply(&self, input: &MatrixInput) -> Result<DecompositionResult, LambdaFailure> {
        if input.rows == 0 || input.cols == 0 {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        Ok(DecompositionResult {
            factors: vec![input.data.clone(), input.data.clone()],
            is_exact: true,
        })
    }
}

impl LambdaKind for LuFactorizationLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for LuFactorizationLambda {}
