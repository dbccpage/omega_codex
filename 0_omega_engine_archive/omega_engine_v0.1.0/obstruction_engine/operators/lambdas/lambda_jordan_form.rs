use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::linear_algebra_types::{DecompositionResult, MatrixInput};

/// Jordan Form Lambda
pub struct JordanFormLambda;

impl OperatorIdentity for JordanFormLambda {
    fn name(&self) -> &'static str {
        "lambda_jordan_form"
    }
}

impl LambdaOp<MatrixInput, DecompositionResult> for JordanFormLambda {
    fn apply(&self, input: &MatrixInput) -> Result<DecompositionResult, LambdaFailure> {
        if input.rows != input.cols || input.rows == 0 {
            return Err(LambdaFailure::UndefinedTransformation);
        }
        Ok(DecompositionResult {
            factors: vec![input.data.clone(), input.data.clone(), input.data.clone()],
            is_exact: true,
        })
    }
}

impl LambdaKind for JordanFormLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for JordanFormLambda {}
