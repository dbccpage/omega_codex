/// Read-only density observables — signal functors η: DensityMatrix → ℝ.
///
/// These are natural transformations that extract scalar invariants
/// from density matrices:
///
/// ```text
/// η_entropy(ρ)   = -Tr(ρ log ρ)
/// η_purity(ρ)    = Tr(ρ²)
/// η_coherence(ρ) = Σ|ρᵢⱼ|
/// ```
///
/// # Algebraic contract
///
/// Observables are **diagnostics only**.
/// They MUST NOT be used for acceptance decisions.
///
/// Acceptance is governed only by:
///   - Φ₁ (primary obstruction norm)
///   - Ξ = ||ρ - ρ_h||₁ (secondary trace distance)
///   - `evaluate_candidate_step`
///
/// Signal flow:
/// ```text
/// ρ → observables → (logging / diagnostics)
/// ρ + h₁ → Ξ → evaluate_candidate_step
/// ```

use crate::obstruction_engine::adapters::density_matrix::DensityMatrix;
use crate::obstruction_engine::types::complex::C64;

// ============================================================================
// Observable trait
// ============================================================================

/// A measurement on a density matrix: ρ → ℝ.
///
/// Observables are read-only signal extractors.
/// They MUST NOT decide search acceptance.
/// Only Ξ and Φ₁ govern descent.
pub trait Observable {
    fn measure(&self, rho: &DensityMatrix) -> f64;
}

/// Von Neumann entropy S(ρ) = -Tr(ρ ln ρ) in nats.
pub struct VonNeumannEntropy;

impl Observable for VonNeumannEntropy {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.von_neumann_entropy()
    }
}

/// Purity Tr(ρ²) ∈ [1/d, 1].
pub struct Purity;

impl Observable for Purity {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.purity()
    }
}

/// l₁-norm of coherence: Σ_{i≠j} |ρ_{ij}|.
pub struct L1Coherence;

impl Observable for L1Coherence {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.l1_coherence()
    }
}

// ============================================================================
// Observables bundle
// ============================================================================

/// Bundle of observables extracted from a density matrix.
/// This is a convenience aggregator for diagnostic reporting only.
pub struct SBEObservables {
    pub entropy_nats: f64,
    pub entropy_bits: f64,
    pub purity: f64,
    pub coherence: f64,
}

impl SBEObservables {
    /// Compute all observables from a density matrix.
    pub fn from_density_matrix(rho: &DensityMatrix) -> Self {
        let entropy_nats = rho.von_neumann_entropy();
        SBEObservables {
            entropy_nats,
            entropy_bits: entropy_nats / std::f64::consts::LN_2,
            purity: rho.purity(),
            coherence: rho.l1_coherence(),
        }
    }
}

// ============================================================================
// Symmetry classifier — DIAGNOSTIC ONLY, NOT ALGEBRAIC
// ============================================================================

/// Heuristic symmetry classification from purity and coherence.
///
/// **WARNING**: This is a diagnostic/logging utility, NOT an algebraic morphism.
/// It MUST NOT be used for search acceptance or descent decisions.
/// Kept for Python adapter compatibility.
#[doc(hidden)]
pub fn classify_symmetry(purity: f64, coherence: f64, dim: usize) -> &'static str {
    let max_mixed_purity = 1.0 / dim as f64;
    if purity > 0.9 {
        "pure"
    } else if purity < max_mixed_purity * 2.0 {
        "maximally_mixed"
    } else if coherence > 0.5 {
        "coherent"
    } else {
        "classical"
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_von_neumann_entropy_observable() {
        let obs = VonNeumannEntropy;
        let dm = DensityMatrix::maximally_mixed(4);
        let entropy = obs.measure(&dm);
        assert!((entropy - 4.0_f64.ln()).abs() < 1e-6);
    }

    #[test]
    fn test_purity_observable() {
        let obs = Purity;
        let dm = DensityMatrix::maximally_mixed(4);
        let purity = obs.measure(&dm);
        assert!((purity - 0.25).abs() < 1e-6);
    }

    #[test]
    fn test_l1_coherence_observable() {
        let obs = L1Coherence;
        let dm = DensityMatrix::maximally_mixed(3);
        let coherence = obs.measure(&dm);
        assert!(coherence >= 0.0);
    }

    #[test]
    fn test_sbe_observables_from_maximally_mixed() {
        let dm = DensityMatrix::maximally_mixed(4);
        let obs = SBEObservables::from_density_matrix(&dm);

        assert!((obs.entropy_nats - 4.0_f64.ln()).abs() < 1e-6);
        assert!((obs.entropy_bits - 2.0).abs() < 1e-6);
        assert!((obs.purity - 0.25).abs() < 1e-6);
        assert!(obs.coherence >= 0.0);
    }

    #[test]
    fn test_sbe_observables_from_pure() {
        let dm = DensityMatrix::pure(&[
            C64::real(1.0),
            C64::ZERO,
            C64::ZERO,
            C64::ZERO,
        ]);

        let obs = SBEObservables::from_density_matrix(&dm);

        assert!(obs.purity > 0.999, "pure state purity should be ~1.0, got {}", obs.purity);
        assert!(obs.entropy_nats.abs() < 1e-10, "pure state entropy should be ~0, got {}", obs.entropy_nats);
    }

    #[test]
    fn test_classify_symmetry_pure() {
        let class = classify_symmetry(0.95, 0.1, 4);
        assert_eq!(class, "pure");
    }

    #[test]
    fn test_classify_symmetry_maximally_mixed() {
        let class = classify_symmetry(0.26, 0.1, 4);
        assert_eq!(class, "maximally_mixed");
    }

    #[test]
    fn test_classify_symmetry_coherent() {
        let class = classify_symmetry(0.6, 0.8, 4);
        assert_eq!(class, "coherent");
    }

    #[test]
    fn test_classify_symmetry_classical() {
        let class = classify_symmetry(0.6, 0.2, 4);
        assert_eq!(class, "classical");
    }
}
