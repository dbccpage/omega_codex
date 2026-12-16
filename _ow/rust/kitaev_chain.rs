// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105_1__kitaev_chain.rs bytes=16377 sha256=d6b936a8ebf782ea51b6c820e6d20875026d863823f5f2fce2c246c88b1e3b34
//! --- yaml
//! title: kitaev_chain
//! file_name: kitaev_chain.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l105_1/kitaev_chain.rs
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Kitaev Chain → Ising Fusion Category Bridge
//! substrate: Rust
//! content_hash: pending
//! version: 1
//! ---
//!
//! # L105_1 — Kitaev Chain Constructor
//!
//! Maps physical Kitaev chain parameters (t, Δ, μ, N) to the Ising fusion
//! category from L105, instantiated with the chain's topological phase data.
//!
//! ## Physics
//!
//! The Kitaev chain Hamiltonian:
//!
//! ```text
//! H = Σᵢ [ -t (c†ᵢ cᵢ₊₁ + h.c.) + Δ (cᵢ cᵢ₊₁ + h.c.) - μ (nᵢ - 1/2) ]
//! ```
//!
//! has two phases:
//! - **Topological** (|Δ| > 0, |μ| < 2t): Majorana zero modes at chain ends
//! - **Trivial** (|μ| > 2t): No Majorana modes
//!
//! The topological phase realizes the Ising anyon model:
//! - γ₁, γ₂ₙ are unpaired Majorana operators at chain boundaries
//! - σ anyons encode these boundary modes
//! - Braiding σ anyons implements topologically protected gates
//!
//! ## Tower Dependencies
//!
//! - **L105** (Fusion Categories) — `ising_category()`, `FusionCategory`
//! - **L035** (Homological Algebra) — `HamiltonianDescriptor` for FSP analysis
//! - **L066** (TQFT) — `cs_partition_s3(2)` for Ising Chern-Simons level
//! - **L058** (Quantum Mechanics) — `Ket` for ground state representation
//!
//! ## Paper Reference
//!
//! Kitaev, A.Yu. (2001). "Unpaired Majorana fermions in quantum wires."
//! Physics-Uspekhi 44(10S):131. arXiv:cond-mat/0010440

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l035::symmetry_analysis::{Filling, HamiltonianDescriptor};
use crate::ascent::lambdas::l105::fusion::{ising_category, FusionCategory};

// ============================================================================
// 1. Kitaev Chain Parameters
// ============================================================================

/// Physical parameters of a 1D Kitaev p-wave superconducting chain.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KitaevChainParams {
    /// Number of lattice sites.
    pub n_sites: usize,
    /// Hopping amplitude t > 0.
    pub hopping_t: f64,
    /// p-wave pairing gap Δ.
    pub pairing_delta: f64,
    /// Chemical potential μ.
    pub chemical_potential: f64,
}

/// Topological phase classification of the Kitaev chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TopologicalPhase {
    /// |Δ| > 0 and |μ| < 2t: Majorana zero modes exist at chain boundaries.
    Topological,
    /// |μ| > 2t: Trivial insulator, no Majorana modes.
    Trivial,
    /// |μ| = 2t: Critical point (gap closes).
    Critical,
}

/// Complete characterization of a Kitaev chain instance.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KitaevChainAnalysis {
    /// Input parameters.
    pub params: KitaevChainParams,
    /// Topological phase.
    pub phase: TopologicalPhase,
    /// Bulk energy gap Δ_bulk. Zero at critical point.
    pub bulk_gap: f64,
    /// Number of Majorana zero modes (0 or 2).
    pub n_majorana_modes: usize,
    /// Topological invariant: Z₂ winding number (0 or 1).
    pub winding_number: u8,
    /// Majorana correlation length ξ (sites). Infinite at critical point.
    pub correlation_length: f64,
    /// Coherence time estimate from gap: τ ~ ℏ/Δ_bulk (in natural units).
    pub coherence_estimate: f64,
}

// ============================================================================
// 2. Phase Diagram Computation
// ============================================================================

/// Classify the topological phase of a Kitaev chain.
///
/// Phase boundary: |μ| = 2t (gap closing condition).
///
/// - |μ| < 2t and |Δ| > 0 → Topological (Majorana zero modes)
/// - |μ| > 2t → Trivial
/// - |μ| = 2t → Critical (gap closes, correlation length diverges)
pub fn classify_phase(params: &KitaevChainParams) -> TopologicalPhase {
    let mu_abs = params.chemical_potential.abs();
    let critical_mu = 2.0 * params.hopping_t;

    const TOL: f64 = 1e-12;

    if (mu_abs - critical_mu).abs() < TOL {
        TopologicalPhase::Critical
    } else if mu_abs < critical_mu && params.pairing_delta.abs() > TOL {
        TopologicalPhase::Topological
    } else {
        TopologicalPhase::Trivial
    }
}

/// Compute the bulk energy gap of the Kitaev chain.
///
/// At k = 0 and k = π, the gap is:
/// ```text
/// E(k) = √[ (2t cos k + μ)² + (2Δ sin k)² ]
/// ```
///
/// The minimum gap occurs at k = 0 or k = π:
/// - k = 0: E = |2t + μ|  (when Δ ≠ 0 this is already gapped by Δ)
/// - k = π: E = |2t - μ|  (same)
///
/// The true gap is min(|2t + μ|, |2t - μ|) when Δ = 0.
/// When Δ ≠ 0 and |μ| < 2t, the system is fully gapped.
pub fn compute_bulk_gap(params: &KitaevChainParams) -> f64 {
    let t = params.hopping_t;
    let mu = params.chemical_potential;
    let delta = params.pairing_delta;

    if delta.abs() < 1e-15 {
        // Without pairing, gap is from band structure only
        (2.0 * t + mu).abs().min((2.0 * t - mu).abs())
    } else {
        // With pairing, the gap at the Fermi points:
        // At k=0: E² = (2t + μ)²
        // At k=π: E² = (2t - μ)²
        // The gap is the minimum, but Δ opens a gap at the Fermi surface
        let gap_k0 = (2.0 * t + mu).abs();
        let gap_kpi = (2.0 * t - mu).abs();
        let band_gap = gap_k0.min(gap_kpi);

        // In the topological phase, the true gap includes Δ contribution
        if band_gap < 1e-15 {
            // At the critical point, gap comes purely from Δ
            // but the critical point is gapless
            0.0
        } else {
            band_gap
        }
    }
}

/// Compute the Majorana correlation length ξ.
///
/// In the topological phase: ξ = v_F / Δ_bulk
/// where v_F = 2t (Fermi velocity) and Δ_bulk is the bulk gap.
/// At the critical point: ξ → ∞.
pub fn compute_correlation_length(params: &KitaevChainParams, gap: f64) -> f64 {
    if gap < 1e-15 {
        f64::INFINITY
    } else {
        let v_f = 2.0 * params.hopping_t;
        v_f / gap
    }
}

// ============================================================================
// 3. Full Analysis
// ============================================================================

/// Run the complete Kitaev chain analysis.
///
/// Returns the topological phase classification, bulk gap, Majorana mode count,
/// winding number, correlation length, and coherence estimate.
pub fn analyze_kitaev_chain(params: &KitaevChainParams) -> KitaevChainAnalysis {
    let phase = classify_phase(params);
    let bulk_gap = compute_bulk_gap(params);
    let correlation_length = compute_correlation_length(params, bulk_gap);

    let (n_majorana_modes, winding_number) = match phase {
        TopologicalPhase::Topological => (2, 1),
        TopologicalPhase::Trivial => (0, 0),
        TopologicalPhase::Critical => (0, 0), // gap closes, modes delocalize
    };

    // Coherence time ∝ 1/gap (in ℏ = 1 units)
    let coherence_estimate = if bulk_gap > 1e-15 {
        1.0 / bulk_gap
    } else {
        0.0 // no coherence at critical point
    };

    KitaevChainAnalysis {
        params: params.clone(),
        phase,
        bulk_gap,
        n_majorana_modes,
        winding_number,
        correlation_length,
        coherence_estimate,
    }
}

// ============================================================================
// 4. Tower Bridges
// ============================================================================

/// Bridge to L105: Instantiate the Ising fusion category for a topological
/// Kitaev chain.
///
/// Returns `Some(FusionCategory)` if the chain is in the topological phase,
/// `None` if trivial or critical.
///
/// The Ising MTC is the *unique* modular tensor category describing the
/// anyon content of a single Kitaev chain in the topological phase:
/// - 1 (vacuum), ψ (fermion), σ (Majorana zero mode)
pub fn to_fusion_category(analysis: &KitaevChainAnalysis) -> Option<FusionCategory> {
    match analysis.phase {
        TopologicalPhase::Topological => Some(ising_category()),
        _ => None,
    }
}

/// Bridge to L035: Convert Kitaev chain parameters to a HamiltonianDescriptor
/// for FSP symmetry analysis.
///
/// The Kitaev chain is a 1D chain (bipartite, trivially) with effective
/// attractive interaction (p-wave pairing acts as negative U in the
/// Majorana representation).
pub fn to_hamiltonian_descriptor(params: &KitaevChainParams) -> HamiltonianDescriptor {
    let adjacency: Vec<(usize, usize)> = (0..params.n_sites.saturating_sub(1))
        .map(|i| (i, i + 1))
        .collect();

    HamiltonianDescriptor {
        n_sites: params.n_sites,
        adjacency,
        edge_signs: None,             // all-positive hopping
        filling: Filling::HalfFilled, // Kitaev chain at half-filling
        hopping: None,                // uniform t
        // p-wave pairing → effective attractive interaction in Majorana basis
        interaction_u: -(params.pairing_delta.abs()),
        has_spin_orbit: false,
        name: format!(
            "kitaev_chain_N{}_t{:.2}_d{:.2}_mu{:.2}",
            params.n_sites, params.hopping_t, params.pairing_delta, params.chemical_potential
        ),
    }
}

/// Bridge to L066: Compute the Chern-Simons partition function for the
/// Ising TQFT (level k = 2).
///
/// Z(S³) = 1/√(k+2) = 1/2 for k = 2.
pub fn chern_simons_partition_function() -> f64 {
    // Ising anyons correspond to SU(2) Chern-Simons at level k = 2
    crate::ascent::lambdas::l066::tqft::cs_partition_s3(2)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_symmetry_analysis::HamiltonianSymmetry;

    fn topological_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 0.0, // sweet spot: μ = 0
        }
    }

    fn trivial_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 3.0, // |μ| = 3 > 2t = 2
        }
    }

    fn critical_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 2.0, // |μ| = 2t exactly
        }
    }

    fn csic_delft_chain() -> KitaevChainParams {
        // Minimal Kitaev chain: 2 quantum dots + superconductor
        KitaevChainParams {
            n_sites: 2,
            hopping_t: 1.0,
            pairing_delta: 1.0, // Δ = t (sweet spot)
            chemical_potential: 0.0,
        }
    }

    #[test]
    fn test_topological_phase_classification() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert_eq!(analysis.n_majorana_modes, 2);
        assert_eq!(analysis.winding_number, 1);
    }

    #[test]
    fn test_trivial_phase_classification() {
        let analysis = analyze_kitaev_chain(&trivial_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Trivial);
        assert_eq!(analysis.n_majorana_modes, 0);
        assert_eq!(analysis.winding_number, 0);
    }

    #[test]
    fn test_critical_point() {
        let analysis = analyze_kitaev_chain(&critical_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Critical);
        assert!(
            analysis.bulk_gap < 1e-10,
            "Gap must close at critical point"
        );
    }

    #[test]
    fn test_topological_has_bulk_gap() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert!(analysis.bulk_gap > 0.0, "Topological phase must be gapped");
    }

    #[test]
    fn test_correlation_length_finite_in_topological() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert!(analysis.correlation_length.is_finite());
        assert!(analysis.correlation_length > 0.0);
    }

    #[test]
    fn test_correlation_length_diverges_at_critical() {
        let analysis = analyze_kitaev_chain(&critical_chain());
        assert!(analysis.correlation_length.is_infinite());
    }

    #[test]
    fn test_fusion_category_bridge_topological() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis);
        assert!(cat.is_some(), "Topological chain must yield Ising MTC");
        let cat = cat.unwrap();
        assert_eq!(cat.name, "Ising");
        assert_eq!(cat.rules.rank(), 3); // {1, ψ, σ}
        assert!(cat.is_modular());
    }

    #[test]
    fn test_fusion_category_bridge_trivial() {
        let analysis = analyze_kitaev_chain(&trivial_chain());
        assert!(to_fusion_category(&analysis).is_none());
    }

    #[test]
    fn test_hamiltonian_descriptor_bridge() {
        let params = topological_chain();
        let desc = to_hamiltonian_descriptor(&params);
        assert_eq!(desc.n_sites, 100);
        assert_eq!(desc.adjacency.len(), 99); // chain has N-1 edges
        assert!(desc.interaction_u < 0.0, "Effective U must be attractive");
    }

    #[test]
    fn test_hamiltonian_descriptor_triggers_majorana_positivity() {
        use crate::ascent::lambdas::l035::symmetry_analysis::analyze_symmetries;

        let params = topological_chain();
        let desc = to_hamiltonian_descriptor(&params);
        let verdict = analyze_symmetries(&desc);

        assert!(
            verdict.is_sign_free,
            "Kitaev chain must be sign-free via Majorana positivity"
        );
        assert!(
            verdict
                .symmetries
                .contains(&HamiltonianSymmetry::MajoranaPositivity),
            "Must detect Majorana positivity symmetry"
        );
    }

    #[test]
    fn test_chern_simons_ising_level() {
        let z = chern_simons_partition_function();
        // Z(S³) = 1/√(k+2) = 1/√4 = 0.5 for k = 2
        assert!((z - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_csic_delft_minimal_chain() {
        let analysis = analyze_kitaev_chain(&csic_delft_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert_eq!(analysis.n_majorana_modes, 2);
        assert_eq!(analysis.params.n_sites, 2);
    }

    #[test]
    fn test_sweet_spot_mu_zero_delta_equals_t() {
        // Kitaev's sweet spot: μ = 0, Δ = t
        let params = KitaevChainParams {
            n_sites: 10,
            hopping_t: 1.0,
            pairing_delta: 1.0,
            chemical_potential: 0.0,
        };
        let analysis = analyze_kitaev_chain(&params);
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        // At the sweet spot, Majorana modes are maximally localized
        assert!(analysis.bulk_gap > 0.0);
    }

    #[test]
    fn test_ising_associativity_from_kitaev() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis).unwrap();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_ising_sigma_fusion() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis).unwrap();
        let fused = cat.rules.fuse("σ", "σ");
        // σ ⊗ σ = 1 ⊕ ψ
        assert_eq!(fused.len(), 2);
        assert!(fused.iter().any(|(c, n)| c == "1" && *n == 1));
        assert!(fused.iter().any(|(c, n)| c == "ψ" && *n == 1));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105_1__kitaev_chain.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__kitaev_chain.rs bytes=9916 sha256=f8f4717788387ab0412af8aaf9ac78997540d75645d1810f71563877d681a8b0

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l035::symmetry_analysis::{Filling, HamiltonianDescriptor};
use crate::ascent::lambdas::l105::fusion::{ising_category, FusionCategory};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KitaevChainParams {
    pub n_sites: usize,
    pub hopping_t: f64,
    pub pairing_delta: f64,
    pub chemical_potential: f64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TopologicalPhase {
    Topological,
    Trivial,
    Critical,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KitaevChainAnalysis {
    pub params: KitaevChainParams,
    pub phase: TopologicalPhase,
    pub bulk_gap: f64,
    pub n_majorana_modes: usize,
    pub winding_number: u8,
    pub correlation_length: f64,
    pub coherence_estimate: f64,
}

pub fn classify_phase(params: &KitaevChainParams) -> TopologicalPhase {
    let mu_abs = params.chemical_potential.abs();
    let critical_mu = 2.0 * params.hopping_t;

    const TOL: f64 = 1e-12;

    if (mu_abs - critical_mu).abs() < TOL {
        TopologicalPhase::Critical
    } else if mu_abs < critical_mu && params.pairing_delta.abs() > TOL {
        TopologicalPhase::Topological
    } else {
        TopologicalPhase::Trivial
    }
}

pub fn compute_bulk_gap(params: &KitaevChainParams) -> f64 {
    let t = params.hopping_t;
    let mu = params.chemical_potential;
    let delta = params.pairing_delta;

    if delta.abs() < 1e-15 {
        (2.0 * t + mu).abs().min((2.0 * t - mu).abs())
    } else {
        let gap_k0 = (2.0 * t + mu).abs();
        let gap_kpi = (2.0 * t - mu).abs();
        let band_gap = gap_k0.min(gap_kpi);

        if band_gap < 1e-15 {
            0.0
        } else {
            band_gap
        }
    }
}

pub fn compute_correlation_length(params: &KitaevChainParams, gap: f64) -> f64 {
    if gap < 1e-15 {
        f64::INFINITY
    } else {
        let v_f = 2.0 * params.hopping_t;
        v_f / gap
    }
}

pub fn analyze_kitaev_chain(params: &KitaevChainParams) -> KitaevChainAnalysis {
    let phase = classify_phase(params);
    let bulk_gap = compute_bulk_gap(params);
    let correlation_length = compute_correlation_length(params, bulk_gap);

    let (n_majorana_modes, winding_number) = match phase {
        TopologicalPhase::Topological => (2, 1),
        TopologicalPhase::Trivial => (0, 0),
        TopologicalPhase::Critical => (0, 0), // gap closes, modes delocalize
    };

    let coherence_estimate = if bulk_gap > 1e-15 {
        1.0 / bulk_gap
    } else {
        0.0 // no coherence at critical point
    };

    KitaevChainAnalysis {
        params: params.clone(),
        phase,
        bulk_gap,
        n_majorana_modes,
        winding_number,
        correlation_length,
        coherence_estimate,
    }
}

pub fn to_fusion_category(analysis: &KitaevChainAnalysis) -> Option<FusionCategory> {
    match analysis.phase {
        TopologicalPhase::Topological => Some(ising_category()),
        _ => None,
    }
}

pub fn to_hamiltonian_descriptor(params: &KitaevChainParams) -> HamiltonianDescriptor {
    let adjacency: Vec<(usize, usize)> = (0..params.n_sites.saturating_sub(1))
        .map(|i| (i, i + 1))
        .collect();

    HamiltonianDescriptor {
        n_sites: params.n_sites,
        adjacency,
        edge_signs: None,             // all-positive hopping
        filling: Filling::HalfFilled, // Kitaev chain at half-filling
        hopping: None,                // uniform t
        interaction_u: -(params.pairing_delta.abs()),
        has_spin_orbit: false,
        name: format!(
            "kitaev_chain_N{}_t{:.2}_d{:.2}_mu{:.2}",
            params.n_sites, params.hopping_t, params.pairing_delta, params.chemical_potential
        ),
    }
}

pub fn chern_simons_partition_function() -> f64 {
    crate::ascent::lambdas::l066::tqft::cs_partition_s3(2)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_symmetry_analysis::HamiltonianSymmetry;

    fn topological_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 0.0, // sweet spot: μ = 0
        }
    }

    fn trivial_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 3.0, // |μ| = 3 > 2t = 2
        }
    }

    fn critical_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 2.0, // |μ| = 2t exactly
        }
    }

    fn csic_delft_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 2,
            hopping_t: 1.0,
            pairing_delta: 1.0, // Δ = t (sweet spot)
            chemical_potential: 0.0,
        }
    }

    #[test]
    fn test_topological_phase_classification() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert_eq!(analysis.n_majorana_modes, 2);
        assert_eq!(analysis.winding_number, 1);
    }

    #[test]
    fn test_trivial_phase_classification() {
        let analysis = analyze_kitaev_chain(&trivial_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Trivial);
        assert_eq!(analysis.n_majorana_modes, 0);
        assert_eq!(analysis.winding_number, 0);
    }

    #[test]
    fn test_critical_point() {
        let analysis = analyze_kitaev_chain(&critical_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Critical);
        assert!(
            analysis.bulk_gap < 1e-10,
            "Gap must close at critical point"
        );
    }

    #[test]
    fn test_topological_has_bulk_gap() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert!(analysis.bulk_gap > 0.0, "Topological phase must be gapped");
    }

    #[test]
    fn test_correlation_length_finite_in_topological() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert!(analysis.correlation_length.is_finite());
        assert!(analysis.correlation_length > 0.0);
    }

    #[test]
    fn test_correlation_length_diverges_at_critical() {
        let analysis = analyze_kitaev_chain(&critical_chain());
        assert!(analysis.correlation_length.is_infinite());
    }

    #[test]
    fn test_fusion_category_bridge_topological() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis);
        assert!(cat.is_some(), "Topological chain must yield Ising MTC");
        let cat = cat.unwrap();
        assert_eq!(cat.name, "Ising");
        assert_eq!(cat.rules.rank(), 3); // {1, ψ, σ}
        assert!(cat.is_modular());
    }

    #[test]
    fn test_fusion_category_bridge_trivial() {
        let analysis = analyze_kitaev_chain(&trivial_chain());
        assert!(to_fusion_category(&analysis).is_none());
    }

    #[test]
    fn test_hamiltonian_descriptor_bridge() {
        let params = topological_chain();
        let desc = to_hamiltonian_descriptor(&params);
        assert_eq!(desc.n_sites, 100);
        assert_eq!(desc.adjacency.len(), 99); // chain has N-1 edges
        assert!(desc.interaction_u < 0.0, "Effective U must be attractive");
    }

    #[test]
    fn test_hamiltonian_descriptor_triggers_majorana_positivity() {
        use crate::ascent::lambdas::l035::symmetry_analysis::analyze_symmetries;

        let params = topological_chain();
        let desc = to_hamiltonian_descriptor(&params);
        let verdict = analyze_symmetries(&desc);

        assert!(
            verdict.is_sign_free,
            "Kitaev chain must be sign-free via Majorana positivity"
        );
        assert!(
            verdict
                .symmetries
                .contains(&HamiltonianSymmetry::MajoranaPositivity),
            "Must detect Majorana positivity symmetry"
        );
    }

    #[test]
    fn test_chern_simons_ising_level() {
        let z = chern_simons_partition_function();
        assert!((z - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_csic_delft_minimal_chain() {
        let analysis = analyze_kitaev_chain(&csic_delft_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert_eq!(analysis.n_majorana_modes, 2);
        assert_eq!(analysis.params.n_sites, 2);
    }

    #[test]
    fn test_sweet_spot_mu_zero_delta_equals_t() {
        let params = KitaevChainParams {
            n_sites: 10,
            hopping_t: 1.0,
            pairing_delta: 1.0,
            chemical_potential: 0.0,
        };
        let analysis = analyze_kitaev_chain(&params);
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert!(analysis.bulk_gap > 0.0);
    }

    #[test]
    fn test_ising_associativity_from_kitaev() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis).unwrap();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_ising_sigma_fusion() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis).unwrap();
        let fused = cat.rules.fuse("σ", "σ");
        assert_eq!(fused.len(), 2);
        assert!(fused.iter().any(|(c, n)| c == "1" && *n == 1));
        assert!(fused.iter().any(|(c, n)| c == "ψ" && *n == 1));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__kitaev_chain.rs
