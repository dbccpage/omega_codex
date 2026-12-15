use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq)]
pub struct Meta00GreedyPhiSelector {
    pub(crate) threshold: f64,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum Meta00GreedyPhiSelectorError {
    #[error("threshold must be finite")]
    NonFiniteThreshold,
}

impl Meta00GreedyPhiSelector {
    pub fn new(threshold: f64) -> Result<Self, Meta00GreedyPhiSelectorError> {
        if !threshold.is_finite() {
            return Err(Meta00GreedyPhiSelectorError::NonFiniteThreshold);
        }
        Ok(Self { threshold })
    }

    pub fn threshold(&self) -> f64 {
        self.threshold
    }
}

impl Sealed for Meta00GreedyPhiSelector {}
impl BaseType for Meta00GreedyPhiSelector {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
