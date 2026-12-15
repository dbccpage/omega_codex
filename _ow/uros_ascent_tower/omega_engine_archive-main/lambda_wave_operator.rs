use crate::obstruction_engine::contracts::traits::operator::LambdaOp;
use crate::obstruction_engine::contracts::traits::operator_identity::{LambdaKind, OperatorIdentity};
use crate::obstruction_engine::types::calculus_types::{PdeInput, PdeResult};
use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use nalgebra::DMatrix;

/// Wave Operator Lambda
pub struct WaveOperatorLambda;

impl OperatorIdentity for WaveOperatorLambda {
    fn name(&self) -> &'static str {
        "lambda_wave_operator"
    }
}

impl LambdaOp<PdeInput, PdeResult> for WaveOperatorLambda {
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

impl LambdaKind for WaveOperatorLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for WaveOperatorLambda {}
