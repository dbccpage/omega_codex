//! codensity.rs
//!
//! Codensity monad derived from Kan extensions.

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "OPERATOR_CODENSITY";

pub struct Codensity {
    // Stub
}

impl Codensity {
    pub fn new() -> Self {
        Self {}
    }
}

pub struct CodensityValidator;

impl Validator<()> for CodensityValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
