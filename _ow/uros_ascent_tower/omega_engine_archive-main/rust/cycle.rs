// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__cycle.rs bytes=2672 sha256=7b542128c6ce7bd2045c3fb546a2a5a55dfde9adb18631f6aa04783fc82e92b9
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::Chain1;
use serde::{Deserialize, Serialize};

/// Validation error for cycle construction.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CycleError {
    #[error("chain is not a cycle: ∂c ≠ 0 (boundary ℓ¹ norm = {boundary_norm})")]
    NonZeroBoundary { boundary_norm: f64 },
}

// ============================================================================
// Cycle1: 1-cycle (edge flow with zero boundary)
// ============================================================================

/// A 1-cycle over a graph: a Chain1 satisfying ∂₁c = 0.
///
/// Mathematically: an element of Z₁(G; ℝ) = ker ∂₁ ⊂ C₁(G; ℝ).
/// Represents circulations — edge flows with zero divergence at every vertex.
///
/// Cannot be constructed directly. Must be built through the cycle builder
/// engine which validates the boundary condition.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cycle1 {
    inner: Chain1,
}

impl Sealed for Cycle1 {}
impl BaseType for Cycle1 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Cycle1 {
    /// Construct from a Chain1 that has been externally verified to have ∂c = 0.
    /// This is pub(crate) — only the cycle builder engine may call this.
    pub(crate) fn from_verified(chain: Chain1) -> Self {
        Self { inner: chain }
    }

    /// View the underlying Chain1.
    pub fn as_chain(&self) -> &Chain1 {
        &self.inner
    }

    /// Consume into the underlying Chain1.
    pub fn into_chain(self) -> Chain1 {
        self.inner
    }

    pub fn coefficients(&self) -> &[f64] {
        self.inner.coefficients()
    }

    pub fn dimension(&self) -> usize {
        self.inner.dimension()
    }

    /// ℓ¹ norm of the cycle.
    pub fn l1_norm(&self) -> f64 {
        self.inner.l1_norm()
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__cycle.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__cycle.rs bytes=1100 sha256=9b964016a2a351a1335f9feda5bad39d00357eaa321ed65355b4a07add801d58
use crate::obstruction_engine::types::{Chain0, Chain1, Cycle1};

use super::chain_arithmetic::ApproxZero;

/// Promote a verified 1-chain into a `Cycle1`.
///
/// The caller supplies the already-computed boundary coefficients. This keeps
/// the helper algebra-local without depending on any removed differential API.
pub fn try_cycle1_from_chain(
    chain: Chain1,
    boundary_coefficients: &[f64],
    eps: f64,
) -> Option<Cycle1> {
    let boundary = Chain0::new(boundary_coefficients.to_vec());
    boundary
        .is_approx_zero(eps)
        .then(|| Cycle1::from_verified(chain))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_cycle_when_boundary_is_zero() {
        let chain = Chain1::new(vec![1.0, -1.0, 0.0]);
        let cycle = try_cycle1_from_chain(chain.clone(), &[0.0, 0.0], 1e-12).unwrap();
        assert_eq!(cycle.into_chain(), chain);
    }

    #[test]
    fn rejects_nonzero_boundary() {
        let chain = Chain1::new(vec![1.0]);
        assert!(try_cycle1_from_chain(chain, &[1.0], 1e-12).is_none());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__cycle.rs
