use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct FragmentDelta {
    pub index: usize,
    pub entropy_before: f64,
    pub entropy_after: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FragmentDeltaError {
    #[error("fragment delta entropy values must be finite")]
    NonFiniteEntropy,
}

impl Sealed for FragmentDelta {}
impl BaseType for FragmentDelta {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl FragmentDelta {
    pub fn new(
        index: usize,
        entropy_before: f64,
        entropy_after: f64,
    ) -> Result<Self, FragmentDeltaError> {
        if !entropy_before.is_finite() || !entropy_after.is_finite() {
            return Err(FragmentDeltaError::NonFiniteEntropy);
        }
        Ok(Self {
            index,
            entropy_before,
            entropy_after,
        })
    }

    pub fn entropy_delta(&self) -> f64 {
        self.entropy_after - self.entropy_before
    }
}
