//! triad.rs
//!
//! Triad functional module.

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "FUNCTIONAL_TRIAD";

#[derive(Debug, Clone)]
pub struct Triad {
    pub p1: f64,
    pub p2: f64,
    pub p3: f64,
}

impl Triad {
    pub fn new(p1: f64, p2: f64, p3: f64) -> Self {
        Self { p1, p2, p3 }
    }

    pub fn compute_functional(&self) -> f64 {
        self.p1 * self.p2 * self.p3
    }
}

pub struct TriadValidator;

impl Validator<()> for TriadValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
