use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

/// An input sequence for the integral test, representing sampled function
/// values or coefficients of a series `{a_0, a_1, a_2, ...}`.
///
/// ## BaseType contract
/// Pure data — no computation, no conversion logic.
#[derive(Debug, Clone, PartialEq)]
pub struct IntegralTestInput {
    pub values: Vec<f64>,
}
impl Sealed for IntegralTestInput {}
impl BaseType for IntegralTestInput {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

/// The bounding result of an integral-based convergence test.
///
/// ## BaseType contract
/// Pure data — carries the integral approximation and computed
/// bounding box `[lower_bound, upper_bound]`.
#[derive(Debug, Clone, PartialEq)]
pub struct IntegralTestResult {
    /// The finite window integral approximation
    pub integral_approx: f64,
    /// Absolute lower bound on the partial sums (if provable)
    pub lower_bound: Option<f64>,
    /// Absolute upper bound on the partial sums (if provable)
    pub upper_bound: Option<f64>,
}
impl Sealed for IntegralTestResult {}
impl BaseType for IntegralTestResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
