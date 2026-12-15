use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq)]
pub struct Meta00Selection {
    pub(crate) selected_index: usize,
    pub(crate) phi_before: f64,
    pub(crate) phi_after: f64,
    pub(crate) phi_delta: f64,
    pub(crate) selected_is_lambda: bool,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum Meta00SelectionError {
    #[error("phi_before must be finite")]
    NonFinitePhiBefore,
    #[error("phi_after must be finite")]
    NonFinitePhiAfter,
    #[error("phi_delta must be finite and positive")]
    InvalidPhiDelta,
}

impl Meta00Selection {
    pub fn new(
        selected_index: usize,
        phi_before: f64,
        phi_after: f64,
        selected_is_lambda: bool,
    ) -> Result<Self, Meta00SelectionError> {
        if !phi_before.is_finite() {
            return Err(Meta00SelectionError::NonFinitePhiBefore);
        }
        if !phi_after.is_finite() {
            return Err(Meta00SelectionError::NonFinitePhiAfter);
        }

        let phi_delta = phi_before - phi_after;
        if !phi_delta.is_finite() || phi_delta <= 0.0 {
            return Err(Meta00SelectionError::InvalidPhiDelta);
        }

        Ok(Self {
            selected_index,
            phi_before,
            phi_after,
            phi_delta,
            selected_is_lambda,
        })
    }

    pub fn selected_index(&self) -> usize {
        self.selected_index
    }
    pub fn phi_before(&self) -> f64 {
        self.phi_before
    }
    pub fn phi_after(&self) -> f64 {
        self.phi_after
    }
    pub fn phi_delta(&self) -> f64 {
        self.phi_delta
    }
    pub fn selected_is_lambda(&self) -> bool {
        self.selected_is_lambda
    }
}

impl Sealed for Meta00Selection {}
impl BaseType for Meta00Selection {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
