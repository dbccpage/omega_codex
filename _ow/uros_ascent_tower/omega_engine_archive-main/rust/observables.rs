// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__observables.rs bytes=2842 sha256=ccc2f2374ed0816677789e3cd96df26d48dc6e205c2968530198f8ee0149bebc
//! Quantum information observables and symmetry classification.
//!
//! These are the natural transformations η: F ⇒ ℝ that extract
//! scalar invariants from density matrices:
//!
//! ```text
//! η_entropy(ρ) = -Tr(ρ log ρ)
//! η_purity(ρ)  = Tr(ρ²)
//! η_coherence(ρ) = Σ|ρᵢⱼ|
//! ```

use super::density_matrix::DensityMatrix;

// ============================================================================
// Observable trait
// ============================================================================

/// A measurement on a density matrix: ρ → ℝ.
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

/// Bundle of SBE observables extracted from a density matrix.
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
// Symmetry classifier
// ============================================================================

/// Classify symmetry from purity and coherence.
///
/// The classifier maps observables → finite symmetry class:
/// Φ: (purity, coherence, dim) → {"pure", "coherent", "classical", "maximally_mixed"}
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__observables.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__observables.rs bytes=1439 sha256=561e33f058dc11021f0f51257740cd5763cef31d3597ea3e5a3d7f05454524c8

use super::density_matrix::DensityMatrix;

pub trait Observable {
    fn measure(&self, rho: &DensityMatrix) -> f64;
}

pub struct VonNeumannEntropy;

impl Observable for VonNeumannEntropy {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.von_neumann_entropy()
    }
}

pub struct Purity;

impl Observable for Purity {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.purity()
    }
}

pub struct L1Coherence;

impl Observable for L1Coherence {
    fn measure(&self, rho: &DensityMatrix) -> f64 {
        rho.l1_coherence()
    }
}

pub struct SBEObservables {
    pub entropy_nats: f64,
    pub entropy_bits: f64,
    pub purity: f64,
    pub coherence: f64,
}

impl SBEObservables {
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
// --- end source: omega_engine_v0.0.1__.oe_legacy__observables.rs
