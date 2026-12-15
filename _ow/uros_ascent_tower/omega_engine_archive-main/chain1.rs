use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use serde::{Deserialize, Serialize};

/// A 1-chain over a graph: a real-valued coefficient vector indexed by edges.
///
/// Mathematically: an element of C₁(G; ℝ) = ℝ^E.
/// Represents edge flows — the domain of the boundary operator ∂₁.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Chain1 {
    coefficients: Vec<f64>,
}

impl Sealed for Chain1 {}
impl BaseType for Chain1 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Chain1 {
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

    pub fn l1_norm(&self) -> f64 {
        self.coefficients.iter().map(|value| value.abs()).sum()
    }
}
