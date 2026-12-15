use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use std::collections::HashMap;

/// An input specifying a spacetime metric and its physical parameters.
///
/// ## BaseType contract
/// Pure data — no computation, no conversion logic.
#[derive(Debug, Clone, PartialEq)]
pub struct MetricTensorInput {
    pub parameters: HashMap<String, f64>,
}
impl Sealed for MetricTensorInput {}
impl BaseType for MetricTensorInput {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

/// Evaluation of spacetime curvature invariants.
///
/// ## BaseType contract
/// Pure data — carries computed invariant scalars like Ricci and Kretschmann.
#[derive(Debug, Clone, PartialEq)]
pub struct SpacetimeInvariantResult {
    pub ricci_scalar: f64,
    pub kretschmann_scalar: f64,
}
impl Sealed for SpacetimeInvariantResult {}
impl BaseType for SpacetimeInvariantResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

/// Classification of the causal and horizon structure of spacetime.
///
/// ## BaseType contract
/// Pure data — carries boolean flags and radii for causal boundaries.
#[derive(Debug, Clone, PartialEq)]
pub struct CausalStructureResult {
    pub has_event_horizon: bool,
    pub event_horizon_radii: Vec<f64>,
    pub has_ergosphere: bool,
    pub is_asymptotically_flat: bool,
}
impl Sealed for CausalStructureResult {}
impl BaseType for CausalStructureResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
