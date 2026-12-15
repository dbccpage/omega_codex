//! approx_kan.rs
//!
//! Approximate Kan Extensions

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "ANALYSIS_APPROX_KAN";

pub struct ApproxKan {
    // Stub
}

impl ApproxKan {
    pub fn new() -> Self {
        Self {}
    }
}

pub struct ApproxKanValidator;

impl Validator<()> for ApproxKanValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
