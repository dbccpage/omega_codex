use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq)]
pub struct CycleLiftSpec {
    pub(crate) cycle_node_indices: Vec<usize>,
    pub(crate) lift_scale: f64,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CycleLiftSpecError {
    #[error("cycle too short: {0}")]
    CycleTooShort(usize),
    #[error("lift scale must be finite")]
    NonFiniteLiftScale,
}

impl CycleLiftSpec {
    pub fn new(
        cycle_node_indices: Vec<usize>,
        lift_scale: f64,
    ) -> Result<Self, CycleLiftSpecError> {
        if cycle_node_indices.len() < 3 {
            return Err(CycleLiftSpecError::CycleTooShort(cycle_node_indices.len()));
        }
        if !lift_scale.is_finite() {
            return Err(CycleLiftSpecError::NonFiniteLiftScale);
        }
        Ok(Self {
            cycle_node_indices,
            lift_scale,
        })
    }

    pub fn cycle_node_indices(&self) -> &[usize] {
        &self.cycle_node_indices
    }

    pub fn lift_scale(&self) -> f64 {
        self.lift_scale
    }
}

impl Sealed for CycleLiftSpec {}
impl BaseType for CycleLiftSpec {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
