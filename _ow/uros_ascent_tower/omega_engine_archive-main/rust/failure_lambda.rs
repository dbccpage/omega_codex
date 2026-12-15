#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LambdaFailure {
    OutsideAdmissibleDomain,
    InvariantViolation,
    UndefinedTransformation,
}
