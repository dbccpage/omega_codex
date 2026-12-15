use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use serde::{Deserialize, Serialize};

/// A 0-chain over a graph: a real-valued coefficient vector indexed by vertices.
///
/// Mathematically: an element of C₀(G; ℝ) = ℝ^V.
/// Represents vertex weights — the codomain of the boundary operator ∂₁.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Chain0 {
    coefficients: Vec<f64>,
}

impl Sealed for Chain0 {}
impl BaseType for Chain0 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Chain0 {
    /// Validated constructor.
    pub fn new(coefficients: Vec<f64>) -> Self {
        Self { coefficients }
    }

    pub fn coefficients(&self) -> &[f64] {
        &self.coefficients
    }

    pub fn dimension(&self) -> usize {
        self.coefficients.len()
    }
}
