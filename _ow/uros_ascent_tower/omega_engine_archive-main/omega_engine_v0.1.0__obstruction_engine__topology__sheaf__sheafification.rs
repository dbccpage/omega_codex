//! sheafification.rs
//!
//! Sheafification Integrator

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "TOPOLOGY_SHEAFIFICATION";

pub struct SheafificationIntegrator {
    // Stub
}

impl SheafificationIntegrator {
    pub fn new() -> Self {
        Self {}
    }
}

pub struct SheafificationValidator;

impl Validator<()> for SheafificationValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
