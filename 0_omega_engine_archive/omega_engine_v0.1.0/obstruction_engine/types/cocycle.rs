use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::cochain::Cochain1;
use serde::{Deserialize, Serialize};

/// Validation error for cocycle construction.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CocycleError {
    #[error("cochain is not a cocycle: Bᵀω ≠ 0 (adjoint divergence ℓ¹ norm = {adjoint_norm})")]
    NonZeroAdjoint { adjoint_norm: f64 },
}

// ============================================================================
// Cocycle1: 1-cocycle (harmonic edge field)
// ============================================================================

/// A 1-cocycle over a graph: a Cochain1 in ker(δ₀*) (= ker Bᵀ).
///
/// Mathematically: for a graph (no 2-cells), ALL 1-cochains are trivially
/// cocycles (ker δ₁ = C¹ since δ₁ doesn't exist). The meaningful subtype
/// is the harmonic component: edge fields orthogonal to exact forms (gradients).
///
/// This type represents the harmonic component from the Hodge decomposition:
/// ker(Bᵀ) ∩ C¹ = { ω ∈ C¹ : Bᵀω = 0 }.
///
/// Cannot be constructed directly. Must be built through the cocycle builder
/// engine which validates the adjoint condition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cocycle1 {
    inner: Cochain1,
}

impl Sealed for Cocycle1 {}
impl BaseType for Cocycle1 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Cocycle1 {
    /// Construct from a Cochain1 that has been externally verified to satisfy Bᵀω = 0.
    /// This is pub(crate) — only the cocycle builder engine may call this.
    pub(crate) fn from_verified(cochain: Cochain1) -> Self {
        Self { inner: cochain }
    }

    /// View the underlying Cochain1.
    pub fn as_cochain(&self) -> &Cochain1 {
        &self.inner
    }

    /// Consume into the underlying Cochain1.
    pub fn into_cochain(self) -> Cochain1 {
        self.inner
    }

    pub fn coefficients(&self) -> &[f64] {
        self.inner.coefficients()
    }

    pub fn dimension(&self) -> usize {
        self.inner.dimension()
    }

    /// ℓ¹ norm of the cocycle (= Φ, the cohomological floor).
    pub fn l1_norm(&self) -> f64 {
        self.inner.l1_norm()
    }
}
