// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l172__holonomy.rs bytes=7607 sha256=2ea51cf6db41557720dcf5453bdd13de862ddb723c5823c5cf1371ae2f4c9979
//! --- yaml
//! title: holonomy
//! file_name: holonomy.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l172/holonomy.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Parallel Transport & Holonomy
//! substrate: Rust
//! content_hash: 2ef3edb8a7d2c297fb0c43cf6cab58a4a97f721d2e4d63e6e434733f6a088ca2
//! version: 4
//! ---
//! # O10: Holonomy
//!
//! One question: **does the world look the same after traversing a closed path?**
//!
//! Given a loop γ: ρ₀ → ρ₁ → ... → ρₙ → ρ₀,
//! the holonomy is the group element Hol(γ) ∈ U(1) that measures how much
//! the state rotated. If Hol(γ) = 1 (identity), the loop is contractible.
//! If Hol(γ) ≠ 1, there is topological curvature — an H¹ obstruction.
//!
//! That is all holonomy is.
//!
//! ## What does NOT belong here
//!
//! - Arithmetic (sum/count averaging) → l005 Differentiation
//! - Field accessors → call the field directly
//! - Open path accumulators → those are just sums, not holonomy
//!
//! ## Tower bridges
//!
//! ```text
//! l021 ReasoningTrajectory → commutator_magnitudes (local curvature κᵢ)
//!   Σκᵢ along a CLOSED path = θ (Berry phase integral)
//!        ↓
//! l172::holonomy_phase(θ) = e^{iθ} ∈ U(1)  [the group element]
//! l172::loop_closes(ρ_start, ρ_end) → bool  [the closure check]
//!        ↓
//! l173::ReasoningSheaf  (non-trivial holonomy → l1_obstruction > 0)
//!        ↓
//! l291::wittgenstein    (obstruction → event horizon)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// The group element: Hol(γ) ∈ U(1)
// ============================================================================

/// The holonomy group element for a closed path γ.
///
/// Hol(γ) = e^{iθ} ∈ U(1) where θ = ∮_γ A (Berry phase / curvature integral).
///
/// This is NOT a scalar. It is a point on the circle U(1) = {e^{iθ} | θ ∈ ℝ}.
/// Two loops with the same phase are homotopic — they enclose the same curvature.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HolonomyElement {
    /// θ = ∮_γ A — the accumulated phase (curvature integral over the closed loop).
    /// Lives in ℝ but acts mod 2π via e^{iθ}.
    pub phase: f64,
}

impl HolonomyElement {
    /// Trivial holonomy: the identity element of U(1).
    pub fn trivial() -> Self {
        Self { phase: 0.0 }
    }

    /// Construct from the accumulated curvature of a closed path.
    pub fn from_phase(theta: f64) -> Self {
        Self { phase: theta }
    }

    /// The group element as (cos θ, sin θ) ∈ U(1) ⊂ ℝ².
    pub fn as_unit_complex(&self) -> (f64, f64) {
        (self.phase.cos(), self.phase.sin())
    }

    /// Is this the identity? |e^{iθ} - 1| < ε.
    ///
    /// Note: checks 2|sin(θ/2)| < ε, NOT |θ| < ε.
    /// θ = 2π gives |e^{iθ} - 1| = 0 — the world DOES look the same.
    /// θ = π gives |e^{iθ} - 1| = 2 — the world is FLIPPED.
    pub fn is_trivial(&self, threshold: f64) -> bool {
        2.0 * (self.phase / 2.0).sin().abs() < threshold
    }

    /// Compose two holonomies (loops concatenated): Hol(γ₁ · γ₂) = Hol(γ₁) + Hol(γ₂).
    /// U(1) group operation: e^{iθ₁} · e^{iθ₂} = e^{i(θ₁+θ₂)}.
    pub fn compose(&self, other: &Self) -> Self {
        Self {
            phase: self.phase + other.phase,
        }
    }

    /// Inverse holonomy: the loop traversed backwards. Hol(γ⁻¹) = -Hol(γ).
    pub fn inverse(&self) -> Self {
        Self { phase: -self.phase }
    }

    /// l¹ obstruction magnitude for l173::ReasoningSheaf.
    ///
    /// Non-trivial holonomy → obstruction to global section gluing.
    /// Returns |e^{iθ} - 1| ∈ [0, 2].
    pub fn l1_obstruction(&self) -> f64 {
        2.0 * (self.phase / 2.0).sin().abs()
    }
}

// ============================================================================
// The closure question
// ============================================================================

/// Does the closed path actually close? ρ_end ≈ ρ_start?
///
/// A path is only a LOOP if it returns to where it started.
/// Holonomy is only defined on loops.
/// On an open path, what you have is just a sum — arithmetic, not geometry.
///
/// Uses trace distance D_tr(ρ_start, ρ_end) < threshold.
pub fn loop_closes(
    rho_start: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
    rho_end: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
    threshold: f64,
) -> bool {
    use crate::ascent::lambdas::l097::sbe::metrics::trace_distance;
    trace_distance(rho_start, rho_end) < threshold
}

/// Compute holonomy from a sequence of signed local curvatures κᵢ along a CLOSED path.
///
/// θ = Σᵢ κᵢ  (discrete Berry phase integral — SIGNED)
/// Hol(γ) = e^{iθ}
///
/// Signed curvature preserves orientation: a clockwise loop and a
/// counterclockwise loop have opposite phases. Using |κ| loses this —
/// γ · γ⁻¹ would give 2Σ|κ| instead of 0.
///
/// Only meaningful if the path is actually closed — caller is responsible
/// for verifying with `loop_closes()` first.
///
/// ## Extension: U(n) Wilson loop
///
/// This is the U(1) case. For non-abelian holonomy (density matrix gauge theory),
/// replace `phase: f64` with a unitary matrix `U ∈ U(n)` and composition
/// with matrix multiplication. That gives the full Wilson loop:
///   W(γ) = P exp(∮_γ A)  where P is path ordering.
/// Topological quantum computation lives there.
pub fn holonomy_from_curvatures(curvatures: &[f64]) -> HolonomyElement {
    // Signed sum — preserves orientation of the loop
    let theta: f64 = curvatures.iter().sum();
    HolonomyElement::from_phase(theta)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_holonomy_is_identity() {
        let h = HolonomyElement::trivial();
        assert!(h.is_trivial(1e-10));
        let (re, im) = h.as_unit_complex();
        assert!((re - 1.0).abs() < 1e-10);
        assert!(im.abs() < 1e-10);
    }

    #[test]
    fn test_full_rotation_is_trivial() {
        // θ = 2π: e^{i2π} = 1 — world looks the same after full rotation
        use std::f64::consts::TAU;
        let h = HolonomyElement::from_phase(TAU);
        assert!(h.is_trivial(1e-10), "2π rotation must be trivial holonomy");
    }

    #[test]
    fn test_half_rotation_is_not_trivial() {
        // θ = π: e^{iπ} = -1 — world is flipped
        use std::f64::consts::PI;
        let h = HolonomyElement::from_phase(PI);
        assert!(
            !h.is_trivial(1e-3),
            "π rotation must be non-trivial holonomy"
        );
        assert!((h.l1_obstruction() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_compose_holonomies() {
        // Two quarter-turns compose to a half-turn
        use std::f64::consts::PI;
        let quarter = HolonomyElement::from_phase(PI / 2.0);
        let half = quarter.compose(&quarter);
        assert!((half.phase - PI).abs() < 1e-10);
    }

    #[test]
    fn test_inverse_holonomy() {
        use std::f64::consts::PI;
        let h = HolonomyElement::from_phase(PI / 3.0);
        let composed = h.compose(&h.inverse());
        assert!(composed.is_trivial(1e-10), "h · h⁻¹ must be trivial");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l172__holonomy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__holonomy.rs bytes=2810 sha256=ce3e8f0d27e7cb4d14a8f471b27764e8926fa443683005ce0f410284c83cd7fa

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HolonomyElement {
    pub phase: f64,
}

impl HolonomyElement {
    pub fn trivial() -> Self {
        Self { phase: 0.0 }
    }

    pub fn from_phase(theta: f64) -> Self {
        Self { phase: theta }
    }

    pub fn as_unit_complex(&self) -> (f64, f64) {
        (self.phase.cos(), self.phase.sin())
    }

    pub fn is_trivial(&self, threshold: f64) -> bool {
        2.0 * (self.phase / 2.0).sin().abs() < threshold
    }

    pub fn compose(&self, other: &Self) -> Self {
        Self {
            phase: self.phase + other.phase,
        }
    }

    pub fn inverse(&self) -> Self {
        Self { phase: -self.phase }
    }

    pub fn l1_obstruction(&self) -> f64 {
        2.0 * (self.phase / 2.0).sin().abs()
    }
}

pub fn loop_closes(
    rho_start: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
    rho_end: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
    threshold: f64,
) -> bool {
    use crate::ascent::lambdas::l097::sbe::metrics::trace_distance;
    trace_distance(rho_start, rho_end) < threshold
}

pub fn holonomy_from_curvatures(curvatures: &[f64]) -> HolonomyElement {
    let theta: f64 = curvatures.iter().sum();
    HolonomyElement::from_phase(theta)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_holonomy_is_identity() {
        let h = HolonomyElement::trivial();
        assert!(h.is_trivial(1e-10));
        let (re, im) = h.as_unit_complex();
        assert!((re - 1.0).abs() < 1e-10);
        assert!(im.abs() < 1e-10);
    }

    #[test]
    fn test_full_rotation_is_trivial() {
        use std::f64::consts::TAU;
        let h = HolonomyElement::from_phase(TAU);
        assert!(h.is_trivial(1e-10), "2π rotation must be trivial holonomy");
    }

    #[test]
    fn test_half_rotation_is_not_trivial() {
        use std::f64::consts::PI;
        let h = HolonomyElement::from_phase(PI);
        assert!(
            !h.is_trivial(1e-3),
            "π rotation must be non-trivial holonomy"
        );
        assert!((h.l1_obstruction() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_compose_holonomies() {
        use std::f64::consts::PI;
        let quarter = HolonomyElement::from_phase(PI / 2.0);
        let half = quarter.compose(&quarter);
        assert!((half.phase - PI).abs() < 1e-10);
    }

    #[test]
    fn test_inverse_holonomy() {
        use std::f64::consts::PI;
        let h = HolonomyElement::from_phase(PI / 3.0);
        let composed = h.compose(&h.inverse());
        assert!(composed.is_trivial(1e-10), "h · h⁻¹ must be trivial");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__holonomy.rs
