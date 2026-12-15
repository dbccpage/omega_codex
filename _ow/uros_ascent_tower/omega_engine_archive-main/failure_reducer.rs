use crate::obstruction_engine::contracts::traits::operator_identity::InvariantId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReducerFailure {
    OutsideAdmissibleDomain,
    InvariantViolation { invariant: InvariantId },
    ReductionUndefined { reason: &'static str },
    NonFiniteInput,
}
