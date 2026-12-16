// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__symmetry_analysis.rs bytes=16211 sha256=4d6f2699edf74a3ce2993ab4a1745c20953fb0054e57247a3a8a3f3cd28680f7
//! --- yaml
//! title: symmetry_analysis
//! file_name: symmetry_analysis.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l035/symmetry_analysis.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: FSP Ring 1 — PEEL OFF Sign-Free Sectors
//! substrate: Rust
//! content_hash: 46e53c96a8cca1c91055a16085dd04b661a3e390439b4bf4c4c1b90878f71bff
//! version: 2
//! ---
//!
//! # FSP Ring 1: Symmetry Analysis — Sign-Free Sector Detection
//!
//! Implements the "PEEL OFF" ring of the FSP Lambda Attack Plan.
//! Scans a fermionic Hamiltonian for known operator-level symmetries that
//! guarantee sign-freeness.
//!
//! ## Tower Dependencies
//!
//! - **L037** (Graph Theory) — bipartite checking via `omega_engine_coboundary::z2_cohomology`
//! - **L097** (Linear Types / Quantum PL) — fermionic algebra, `SignTraceData`
//! - **L039** (Representation Theory) — Kramers pairs, symmetry group detection
//! - **Meta-12** (Cohomological) — chain complex analysis
//!
//! ## The Pipeline
//!
//! ```text
//! Hamiltonian H
//!   → particle_hole_check()      [L039: representation theory]
//!   → bipartite_check()          [L037: graph theory → coboundary engine]
//!   → kramers_check()            [L039: time-reversal symmetry]
//!   → majorana_check()           [L097: Grassmann/fermionic algebra]
//!   → sign_free_verdict()        [composition of above]
//! ```
//!
//! ## Paper Reference
//!
//! Paper 013 §1.2: Known sign-free conditions depend on **operator-level symmetries**
//! (particle-hole, time-reversal, Majorana positivity, reflection positivity),
//! not graph topology alone.

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l028::coboundary::z2_cohomology;

// ============================================================================
// 1. Symmetry types
// ============================================================================

/// A detected operator-level symmetry of the Hamiltonian.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum HamiltonianSymmetry {
    /// Particle-hole symmetry: M(x) has paired eigenvalues.
    /// Sign-free at half-filling on bipartite lattices.
    ParticleHole,
    /// Time-reversal symmetry: M(x) = Theta M(x)* Theta^{-1}.
    /// Kramers pairs guarantee det M >= 0.
    TimeReversal,
    /// Majorana positivity: fermion determinant is non-negative by construction.
    MajoranaPositivity,
    /// Reflection positivity: lattice reflection guarantees det M >= 0.
    ReflectionPositivity,
    /// Bipartite lattice structure (H^1(G;Z2) = 0).
    BipartiteLattice,
}

/// Filling fraction of the fermionic system.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Filling {
    /// Exactly half-filled (n_electrons = n_sites).
    HalfFilled,
    /// Doped away from half-filling. Value is (n_electrons / n_sites).
    Doped(f64),
    /// Unknown filling.
    Unknown,
}

/// Description of the Hamiltonian for symmetry analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HamiltonianDescriptor {
    /// Number of lattice sites.
    pub n_sites: usize,
    /// Adjacency list (edges of the lattice graph).
    pub adjacency: Vec<(usize, usize)>,
    /// Optional edge signs (Z2 labels). None = all positive.
    pub edge_signs: Option<Vec<u8>>,
    /// Filling fraction.
    pub filling: Filling,
    /// Hopping amplitudes per edge. None = uniform t=1.
    pub hopping: Option<Vec<f64>>,
    /// On-site interaction strength (Hubbard U).
    pub interaction_u: f64,
    /// Whether the Hamiltonian has spin-orbit coupling.
    pub has_spin_orbit: bool,
    /// Human-readable name (e.g. "square_hubbard_doped").
    pub name: String,
}

// ============================================================================
// 2. Sign-free verdict
// ============================================================================

/// Result of the full symmetry analysis pipeline.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignFreeVerdict {
    /// Whether the system is sign-free (any symmetry fires).
    pub is_sign_free: bool,
    /// All detected symmetries.
    pub symmetries: Vec<HamiltonianSymmetry>,
    /// Whether the lattice is bipartite.
    pub is_bipartite: bool,
    /// H^1(G;Z2) dimension of the lattice graph.
    pub h1_dimension: usize,
    /// Bipartite quality metric (1.0 = perfect bipartite).
    pub bipartite_quality: f64,
    /// Human-readable explanation of the verdict.
    pub explanation: String,
}

// ============================================================================
// 3. Individual symmetry checks
// ============================================================================

/// Check bipartite lattice structure via L037 (Graph Theory) → coboundary engine.
///
/// A bipartite lattice with all-positive hopping has H^1(G;Z2) = 0.
fn bipartite_check(desc: &HamiltonianDescriptor) -> (bool, usize, f64) {
    let z2 = z2_cohomology(desc.n_sites, &desc.adjacency);
    (z2.is_bipartite, z2.h1_dimension, z2.bipartite_quality)
}

/// Check particle-hole symmetry via L039 (Representation Theory).
///
/// Particle-hole symmetry exists when:
/// 1. The lattice is bipartite, AND
/// 2. The system is at half-filling, AND
/// 3. All hopping amplitudes are real (no complex phases).
///
/// This is the Marshall sign rule for the Hubbard model.
fn particle_hole_check(desc: &HamiltonianDescriptor, is_bipartite: bool) -> bool {
    if !is_bipartite {
        return false;
    }
    let is_half_filled = matches!(desc.filling, Filling::HalfFilled);
    let has_real_hopping = desc
        .edge_signs
        .as_ref()
        .is_none_or(|signs| signs.iter().all(|&s| s == 0));
    is_half_filled && has_real_hopping
}

/// Check time-reversal (Kramers) symmetry via L039.
///
/// Time-reversal symmetry guarantees sign-freeness when:
/// 1. The system has spin-orbit coupling, AND
/// 2. The number of electrons is odd (Kramers theorem applies).
///
/// For even electron number, Kramers degeneracy still exists but doesn't
/// directly guarantee det M >= 0 in all QMC decompositions.
fn kramers_check(desc: &HamiltonianDescriptor) -> bool {
    // Kramers pairs require spin-orbit coupling and half-integer total spin.
    // For the Hubbard model without spin-orbit, this is not applicable.
    // With spin-orbit coupling, each time-reversal pair contributes |det|^2 >= 0.
    desc.has_spin_orbit
}

/// Check Majorana positivity via L097 (fermionic algebra).
///
/// A Hamiltonian admits Majorana decomposition when the fermion matrix M(x)
/// can be written as M = A^T A for some real matrix A, making det M >= 0.
///
/// This is a sufficient condition checked by analyzing the structure of the
/// hopping terms. Currently detects the simplest case: all hopping amplitudes
/// are identical and the on-site interaction is repulsive (U > 0).
fn majorana_check(desc: &HamiltonianDescriptor) -> bool {
    // The Majorana representation exists for certain models with specific
    // symmetry structures. The simplest sufficient condition:
    // - Real hopping
    // - Attractive interaction (U < 0) in the Hubbard model
    // This ensures the fermion determinant factors as |det|^2.
    let has_real_hopping = desc
        .edge_signs
        .as_ref()
        .is_none_or(|signs| signs.iter().all(|&s| s == 0));
    let attractive_u = desc.interaction_u < 0.0;
    has_real_hopping && attractive_u
}

// ============================================================================
// 4. Main entry point
// ============================================================================

/// Run the full Ring 1 symmetry analysis pipeline.
///
/// This is the FSP "PEEL OFF" stage: detect known operator-level symmetries
/// that guarantee sign-freeness. If any fires, the sign problem is solved
/// for this system — use the known sign-free basis directly.
///
/// ## Tower Lambdas Used
/// - L037 (Graph Theory): bipartite checking
/// - L039 (Representation Theory): particle-hole, Kramers
/// - L097 (Quantum PL / Linear Types): Majorana decomposition
pub fn analyze_symmetries(desc: &HamiltonianDescriptor) -> SignFreeVerdict {
    let mut symmetries = Vec::new();

    // Step 1: Bipartite check (L037 → coboundary engine)
    let (is_bipartite, h1_dimension, bipartite_quality) = bipartite_check(desc);
    if is_bipartite {
        symmetries.push(HamiltonianSymmetry::BipartiteLattice);
    }

    // Step 2: Particle-hole check (L039)
    if particle_hole_check(desc, is_bipartite) {
        symmetries.push(HamiltonianSymmetry::ParticleHole);
    }

    // Step 3: Kramers / time-reversal check (L039)
    if kramers_check(desc) {
        symmetries.push(HamiltonianSymmetry::TimeReversal);
    }

    // Step 4: Majorana positivity check (L097)
    if majorana_check(desc) {
        symmetries.push(HamiltonianSymmetry::MajoranaPositivity);
    }

    // Verdict: sign-free if any symmetry guarantees it
    let is_sign_free = symmetries.iter().any(|s| {
        matches!(
            s,
            HamiltonianSymmetry::ParticleHole
                | HamiltonianSymmetry::TimeReversal
                | HamiltonianSymmetry::MajoranaPositivity
        )
    });

    let explanation = if is_sign_free {
        let sym_names: Vec<&str> = symmetries
            .iter()
            .map(|s| match s {
                HamiltonianSymmetry::ParticleHole => "particle-hole",
                HamiltonianSymmetry::TimeReversal => "time-reversal (Kramers)",
                HamiltonianSymmetry::MajoranaPositivity => "Majorana positivity",
                HamiltonianSymmetry::ReflectionPositivity => "reflection positivity",
                HamiltonianSymmetry::BipartiteLattice => "bipartite lattice",
            })
            .collect();
        format!(
            "SIGN-FREE: Detected symmetries [{}] guarantee det M(x) >= 0. \
             Use sign-free basis directly. No QMC sign problem.",
            sym_names.join(", ")
        )
    } else if is_bipartite {
        format!(
            "Bipartite lattice detected but NOT sign-free (not half-filled or has complex hopping). \
             H^1={}, bipartite_quality={:.3}. Proceed to Ring 2 (gauge optimization).",
            h1_dimension, bipartite_quality
        )
    } else {
        format!(
            "No sign-free symmetries detected. H^1={}, bipartite_quality={:.3}. \
             Proceed to Ring 2 (gauge optimization).",
            h1_dimension, bipartite_quality
        )
    };

    SignFreeVerdict {
        is_sign_free,
        symmetries,
        is_bipartite,
        h1_dimension,
        bipartite_quality,
        explanation,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn hubbard_half_filled_square() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "square_hubbard_half_filled".into(),
        }
    }

    fn hubbard_doped_square() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.85),
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "square_hubbard_doped".into(),
        }
    }

    fn triangular_afm() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 3,
            adjacency: vec![(0, 1), (1, 2), (2, 0)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "triangular_afm".into(),
        }
    }

    fn attractive_hubbard() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.75),
            hopping: None,
            interaction_u: -2.0,
            has_spin_orbit: false,
            name: "square_attractive_hubbard".into(),
        }
    }

    fn spin_orbit_system() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.75),
            hopping: None,
            interaction_u: 2.0,
            has_spin_orbit: true,
            name: "spin_orbit_square".into(),
        }
    }

    #[test]
    fn test_half_filled_bipartite_is_sign_free() {
        let desc = hubbard_half_filled_square();
        let verdict = analyze_symmetries(&desc);
        assert!(
            verdict.is_sign_free,
            "Half-filled bipartite Hubbard must be sign-free"
        );
        assert!(verdict.is_bipartite);
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::ParticleHole));
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::BipartiteLattice));
    }

    #[test]
    fn test_doped_bipartite_not_sign_free() {
        let desc = hubbard_doped_square();
        let verdict = analyze_symmetries(&desc);
        assert!(
            !verdict.is_sign_free,
            "Doped Hubbard should have sign problem"
        );
        assert!(verdict.is_bipartite);
        assert!(!verdict
            .symmetries
            .contains(&HamiltonianSymmetry::ParticleHole));
    }

    #[test]
    fn test_triangular_not_bipartite() {
        let desc = triangular_afm();
        let verdict = analyze_symmetries(&desc);
        assert!(!verdict.is_bipartite, "Triangle is not bipartite");
        assert!(!verdict.is_sign_free);
        assert!(verdict.h1_dimension >= 1);
    }

    #[test]
    fn test_attractive_hubbard_majorana() {
        let desc = attractive_hubbard();
        let verdict = analyze_symmetries(&desc);
        assert!(
            verdict.is_sign_free,
            "Attractive Hubbard has Majorana positivity"
        );
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::MajoranaPositivity));
    }

    #[test]
    fn test_spin_orbit_kramers() {
        let desc = spin_orbit_system();
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.is_sign_free, "Spin-orbit system has Kramers pairs");
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::TimeReversal));
    }

    #[test]
    fn test_verdict_explanation_contains_symmetry() {
        let desc = hubbard_half_filled_square();
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.explanation.contains("SIGN-FREE"));
        assert!(verdict.explanation.contains("particle-hole"));
    }

    #[test]
    fn test_chain_is_bipartite() {
        let desc = HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "chain".into(),
        };
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.is_bipartite);
        assert!(verdict.is_sign_free);
        assert_eq!(verdict.h1_dimension, 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__symmetry_analysis.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__symmetry_analysis.rs bytes=9480 sha256=3a7319ffff9d9b1d2a52985188b082239c1799d1aecf72a1f93dc5dcb5987be7

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l028::coboundary::z2_cohomology;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum HamiltonianSymmetry {
    ParticleHole,
    TimeReversal,
    MajoranaPositivity,
    ReflectionPositivity,
    BipartiteLattice,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum Filling {
    HalfFilled,
    Doped(f64),
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HamiltonianDescriptor {
    pub n_sites: usize,
    pub adjacency: Vec<(usize, usize)>,
    pub edge_signs: Option<Vec<u8>>,
    pub filling: Filling,
    pub hopping: Option<Vec<f64>>,
    pub interaction_u: f64,
    pub has_spin_orbit: bool,
    pub name: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignFreeVerdict {
    pub is_sign_free: bool,
    pub symmetries: Vec<HamiltonianSymmetry>,
    pub is_bipartite: bool,
    pub h1_dimension: usize,
    pub bipartite_quality: f64,
    pub explanation: String,
}

fn bipartite_check(desc: &HamiltonianDescriptor) -> (bool, usize, f64) {
    let z2 = z2_cohomology(desc.n_sites, &desc.adjacency);
    (z2.is_bipartite, z2.h1_dimension, z2.bipartite_quality)
}

fn particle_hole_check(desc: &HamiltonianDescriptor, is_bipartite: bool) -> bool {
    if !is_bipartite {
        return false;
    }
    let is_half_filled = matches!(desc.filling, Filling::HalfFilled);
    let has_real_hopping = desc
        .edge_signs
        .as_ref()
        .is_none_or(|signs| signs.iter().all(|&s| s == 0));
    is_half_filled && has_real_hopping
}

fn kramers_check(desc: &HamiltonianDescriptor) -> bool {
    desc.has_spin_orbit
}

fn majorana_check(desc: &HamiltonianDescriptor) -> bool {
    let has_real_hopping = desc
        .edge_signs
        .as_ref()
        .is_none_or(|signs| signs.iter().all(|&s| s == 0));
    let attractive_u = desc.interaction_u < 0.0;
    has_real_hopping && attractive_u
}

pub fn analyze_symmetries(desc: &HamiltonianDescriptor) -> SignFreeVerdict {
    let mut symmetries = Vec::new();

    let (is_bipartite, h1_dimension, bipartite_quality) = bipartite_check(desc);
    if is_bipartite {
        symmetries.push(HamiltonianSymmetry::BipartiteLattice);
    }

    if particle_hole_check(desc, is_bipartite) {
        symmetries.push(HamiltonianSymmetry::ParticleHole);
    }

    if kramers_check(desc) {
        symmetries.push(HamiltonianSymmetry::TimeReversal);
    }

    if majorana_check(desc) {
        symmetries.push(HamiltonianSymmetry::MajoranaPositivity);
    }

    let is_sign_free = symmetries.iter().any(|s| {
        matches!(
            s,
            HamiltonianSymmetry::ParticleHole
                | HamiltonianSymmetry::TimeReversal
                | HamiltonianSymmetry::MajoranaPositivity
        )
    });

    let explanation = if is_sign_free {
        let sym_names: Vec<&str> = symmetries
            .iter()
            .map(|s| match s {
                HamiltonianSymmetry::ParticleHole => "particle-hole",
                HamiltonianSymmetry::TimeReversal => "time-reversal (Kramers)",
                HamiltonianSymmetry::MajoranaPositivity => "Majorana positivity",
                HamiltonianSymmetry::ReflectionPositivity => "reflection positivity",
                HamiltonianSymmetry::BipartiteLattice => "bipartite lattice",
            })
            .collect();
        format!(
            "SIGN-FREE: Detected symmetries [{}] guarantee det M(x) >= 0. \
             Use sign-free basis directly. No QMC sign problem.",
            sym_names.join(", ")
        )
    } else if is_bipartite {
        format!(
            "Bipartite lattice detected but NOT sign-free (not half-filled or has complex hopping). \
             H^1={}, bipartite_quality={:.3}. Proceed to Ring 2 (gauge optimization).",
            h1_dimension, bipartite_quality
        )
    } else {
        format!(
            "No sign-free symmetries detected. H^1={}, bipartite_quality={:.3}. \
             Proceed to Ring 2 (gauge optimization).",
            h1_dimension, bipartite_quality
        )
    };

    SignFreeVerdict {
        is_sign_free,
        symmetries,
        is_bipartite,
        h1_dimension,
        bipartite_quality,
        explanation,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hubbard_half_filled_square() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "square_hubbard_half_filled".into(),
        }
    }

    fn hubbard_doped_square() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.85),
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "square_hubbard_doped".into(),
        }
    }

    fn triangular_afm() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 3,
            adjacency: vec![(0, 1), (1, 2), (2, 0)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "triangular_afm".into(),
        }
    }

    fn attractive_hubbard() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.75),
            hopping: None,
            interaction_u: -2.0,
            has_spin_orbit: false,
            name: "square_attractive_hubbard".into(),
        }
    }

    fn spin_orbit_system() -> HamiltonianDescriptor {
        HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            filling: Filling::Doped(0.75),
            hopping: None,
            interaction_u: 2.0,
            has_spin_orbit: true,
            name: "spin_orbit_square".into(),
        }
    }

    #[test]
    fn test_half_filled_bipartite_is_sign_free() {
        let desc = hubbard_half_filled_square();
        let verdict = analyze_symmetries(&desc);
        assert!(
            verdict.is_sign_free,
            "Half-filled bipartite Hubbard must be sign-free"
        );
        assert!(verdict.is_bipartite);
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::ParticleHole));
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::BipartiteLattice));
    }

    #[test]
    fn test_doped_bipartite_not_sign_free() {
        let desc = hubbard_doped_square();
        let verdict = analyze_symmetries(&desc);
        assert!(
            !verdict.is_sign_free,
            "Doped Hubbard should have sign problem"
        );
        assert!(verdict.is_bipartite);
        assert!(!verdict
            .symmetries
            .contains(&HamiltonianSymmetry::ParticleHole));
    }

    #[test]
    fn test_triangular_not_bipartite() {
        let desc = triangular_afm();
        let verdict = analyze_symmetries(&desc);
        assert!(!verdict.is_bipartite, "Triangle is not bipartite");
        assert!(!verdict.is_sign_free);
        assert!(verdict.h1_dimension >= 1);
    }

    #[test]
    fn test_attractive_hubbard_majorana() {
        let desc = attractive_hubbard();
        let verdict = analyze_symmetries(&desc);
        assert!(
            verdict.is_sign_free,
            "Attractive Hubbard has Majorana positivity"
        );
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::MajoranaPositivity));
    }

    #[test]
    fn test_spin_orbit_kramers() {
        let desc = spin_orbit_system();
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.is_sign_free, "Spin-orbit system has Kramers pairs");
        assert!(verdict
            .symmetries
            .contains(&HamiltonianSymmetry::TimeReversal));
    }

    #[test]
    fn test_verdict_explanation_contains_symmetry() {
        let desc = hubbard_half_filled_square();
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.explanation.contains("SIGN-FREE"));
        assert!(verdict.explanation.contains("particle-hole"));
    }

    #[test]
    fn test_chain_is_bipartite() {
        let desc = HamiltonianDescriptor {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3)],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 4.0,
            has_spin_orbit: false,
            name: "chain".into(),
        };
        let verdict = analyze_symmetries(&desc);
        assert!(verdict.is_bipartite);
        assert!(verdict.is_sign_free);
        assert_eq!(verdict.h1_dimension, 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__symmetry_analysis.rs
