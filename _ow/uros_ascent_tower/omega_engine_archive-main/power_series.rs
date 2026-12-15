use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

/// A power series represented by its coefficient sequence {a_0, a_1, a_2, ...}.
///
/// ## BaseType contract
///
/// Pure data — no computation, no conversion logic.
/// The sequence `coefficients[n]` = coefficient of x^n.
#[derive(Debug, Clone, PartialEq)]
pub struct PowerSeriesInput {
    pub coefficients: Vec<f64>,
}
impl Sealed for PowerSeriesInput {}
impl BaseType for PowerSeriesInput {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

/// The result of a convergence test on a power series.
///
/// ## BaseType contract
///
/// Pure data — carries the radius of convergence, whether the series
/// converges, and the computed limit ratio.
#[derive(Debug, Clone, PartialEq)]
pub struct ConvergenceResult {
    /// Radius of convergence R. `f64::INFINITY` for everywhere-convergent series.
    pub radius: f64,
    /// Whether the series converges (R > 0).
    pub converges: bool,
    /// The computed limit ratio L = lim |a_{n+1}/a_n|. R = 1/L.
    pub ratio_limit: f64,
}
impl Sealed for ConvergenceResult {}
impl BaseType for ConvergenceResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
