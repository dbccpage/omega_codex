use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SignValue {
    Negative,
    Zero,
    Positive,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SignValueError {
    #[error("sign value must be -1, 0, or 1")]
    InvalidValue,
}

impl Sealed for SignValue {}
impl BaseType for SignValue {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl SignValue {
    pub fn from_i8(value: i8) -> Result<Self, SignValueError> {
        match value {
            -1 => Ok(Self::Negative),
            0 => Ok(Self::Zero),
            1 => Ok(Self::Positive),
            _ => Err(SignValueError::InvalidValue),
        }
    }

    pub fn as_i8(self) -> i8 {
        match self {
            Self::Negative => -1,
            Self::Zero => 0,
            Self::Positive => 1,
        }
    }
}
