use serde::{Deserialize, Serialize};

pub trait ValidationViolation: std::fmt::Debug + Send + Sync + Serialize + 'static {
    fn code(&self) -> &'static str;
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ValidationFailureMode {
    InvalidInput,
    SignatureMismatch,
    MissingDeclaredProperty,
    UntypedValidationOutput,
    ValidationLawViolation,
}

impl ValidationViolation for ValidationFailureMode {
    fn code(&self) -> &'static str {
        match self {
            Self::InvalidInput => "invalid_input",
            Self::SignatureMismatch => "signature_mismatch",
            Self::MissingDeclaredProperty => "missing_declared_property",
            Self::UntypedValidationOutput => "untyped_validation_output",
            Self::ValidationLawViolation => "validation_law_violation",
        }
    }
}
