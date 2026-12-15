// # Operator Interface
//
// Provides the runtime execution trait for operators processed by Meta-00.

use crate::obstruction_engine::types::obstruction::Obstruction;

/// Exact categorization of operator types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperatorKind {
    Lambda,
    Reducer,
    Transform,
}

/// Typed failure for operator application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OperatorFailure {
    ComputationFailed,
    DomainMismatch,
}

pub trait Operator {
    fn kind(&self) -> OperatorKind;
    fn apply(&self, obs: Obstruction) -> Result<Obstruction, OperatorFailure>;
}
