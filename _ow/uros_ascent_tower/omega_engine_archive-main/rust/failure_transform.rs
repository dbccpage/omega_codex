#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransformFailure {
    OutsideAdmissibleDomain,
    InvariantViolation,
    UndefinedTransformation,
}
