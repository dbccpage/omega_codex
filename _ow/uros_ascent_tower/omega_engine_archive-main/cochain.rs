use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use serde::{Deserialize, Serialize};

/// Validation error for cochain construction.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CochainError {
    #[error("cochain dimension mismatch: expected {expected}, got {actual}")]
    DimensionMismatch { expected: usize, actual: usize },
    #[error("non-finite coefficient at index {0}")]
    NonFiniteCoefficient(usize),
}

// ============================================================================
// Cochain0: 0-cochain (vertex potential)
// ============================================================================

/// A 0-cochain over a graph: a real-valued function on vertices.
///
/// Mathematically: an element of C⁰(G; ℝ) = ℝ^V.
/// Represents vertex potentials — the domain of the coboundary operator δ₀.
///
/// Note: `Section` is the named-node presentation of this same mathematical
/// object. `Cochain0` is the indexed representation, built from a Section
/// + graph via the cochain builder engine.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cochain0 {
    coefficients: Vec<f64>,
}

impl Sealed for Cochain0 {}
impl BaseType for Cochain0 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Cochain0 {
    /// Validated constructor. Length must match graph vertex count.
    pub fn new(coefficients: Vec<f64>, num_nodes: usize) -> Result<Self, CochainError> {
        if coefficients.len() != num_nodes {
            return Err(CochainError::DimensionMismatch {
                expected: num_nodes,
                actual: coefficients.len(),
            });
        }
        coefficients
            .iter()
            .enumerate()
            .find(|(_, v)| !v.is_finite())
            .map(|(i, _)| Err(CochainError::NonFiniteCoefficient(i)))
            .unwrap_or(Ok(Self { coefficients }))
    }

    /// Zero 0-cochain of given dimension.
    pub fn zero(num_nodes: usize) -> Self {
        Self {
            coefficients: vec![0.0; num_nodes],
        }
    }

    pub fn coefficients(&self) -> &[f64] {
        &self.coefficients
    }

    pub fn dimension(&self) -> usize {
        self.coefficients.len()
    }
}

// ============================================================================
// Cochain1: 1-cochain (edge measurement / field)
// ============================================================================

/// A 1-cochain over a graph: a real-valued function on edges.
///
/// Mathematically: an element of C¹(G; ℝ) = ℝ^E.
/// Represents edge measurements / fields — this is τ in the Hodge solver.
/// The codomain of the coboundary operator δ₀.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cochain1 {
    coefficients: Vec<f64>,
}

impl Sealed for Cochain1 {}
impl BaseType for Cochain1 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Cochain1 {
    /// Validated constructor. Length must match graph edge count.
    pub fn new(coefficients: Vec<f64>, num_edges: usize) -> Result<Self, CochainError> {
        if coefficients.len() != num_edges {
            return Err(CochainError::DimensionMismatch {
                expected: num_edges,
                actual: coefficients.len(),
            });
        }
        coefficients
            .iter()
            .enumerate()
            .find(|(_, v)| !v.is_finite())
            .map(|(i, _)| Err(CochainError::NonFiniteCoefficient(i)))
            .unwrap_or(Ok(Self { coefficients }))
    }

    /// Zero 1-cochain of given dimension.
    pub fn zero(num_edges: usize) -> Self {
        Self {
            coefficients: vec![0.0; num_edges],
        }
    }

    pub fn coefficients(&self) -> &[f64] {
        &self.coefficients
    }

    pub fn dimension(&self) -> usize {
        self.coefficients.len()
    }

    /// ℓ¹ norm: ||τ||₁ = Σ|τₑ|
    pub fn l1_norm(&self) -> f64 {
        self.coefficients.iter().map(|c| c.abs()).sum()
    }
}

// ============================================================================
// Cochain2: 2-cochain (measurement on 2-cells / faces)
// ============================================================================

/// A 2-cochain over a simplicial complex: a real-valued function on faces.
///
/// Mathematically: an element of C²(K; ℝ) = ℝ^F.
/// Represents face measurements — the codomain of the coboundary operator δ₁.
/// Each value is the circulation of an edge field around a face boundary.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cochain2 {
    coefficients: Vec<f64>,
}

impl Sealed for Cochain2 {}
impl BaseType for Cochain2 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Cochain2 {
    /// Validated constructor. Length must match complex face count.
    pub fn new(coefficients: Vec<f64>, num_faces: usize) -> Result<Self, CochainError> {
        if coefficients.len() != num_faces {
            return Err(CochainError::DimensionMismatch {
                expected: num_faces,
                actual: coefficients.len(),
            });
        }
        coefficients
            .iter()
            .enumerate()
            .find(|(_, v)| !v.is_finite())
            .map(|(i, _)| Err(CochainError::NonFiniteCoefficient(i)))
            .unwrap_or(Ok(Self { coefficients }))
    }

    /// Zero 2-cochain of given dimension.
    pub fn zero(num_faces: usize) -> Self {
        Self {
            coefficients: vec![0.0; num_faces],
        }
    }

    pub fn coefficients(&self) -> &[f64] {
        &self.coefficients
    }

    pub fn dimension(&self) -> usize {
        self.coefficients.len()
    }

    /// ℓ¹ norm: ||ω||₁ = Σ|ωᶠ|
    pub fn l1_norm(&self) -> f64 {
        self.coefficients.iter().map(|c| c.abs()).sum()
    }
}
