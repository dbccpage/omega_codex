#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum OperatorFailure {
    #[error("invalid input")]
    InvalidInput,
    #[error("operator composition mismatch")]
    CompositionMismatch,
    #[error("invariant violation: {0}")]
    InvariantViolation(String),
}
