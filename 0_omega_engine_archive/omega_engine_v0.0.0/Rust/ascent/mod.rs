//! --- yaml
//! title: ascent
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # The Omniversal Ascent: Meta-11 through Meta-20
//!
//! The FSP is NP-hard at ground level. Lifted through a tower of categories
//! connected by adjunctions, it becomes classification — and classification
//! is counting.
//!
//! At Meta-10 (the Anomalon): "can we sample Z(H)?"
//! At Meta-12 (Cohomological): "compute H^1(G; Z_2)"
//! At Meta-15 (HoTT): "count maps BG -> BZ_2"
//! That count is 2^{beta_1(G)}.

pub mod affine;
pub mod cohomological;
pub mod topos_boundary;
pub mod magic_gap_gate;
pub mod hott;
pub mod conformal;
pub mod rewrite_engine;
pub mod proof_types;
pub mod kolmogorov;
pub mod orbit_reduction;
pub mod symmetry_break;
pub mod tower;

use std::fmt;

// ============================================================================
// Core types shared across the tower
// ============================================================================

/// The FSP problem description: a lattice with adjacency and optional signs.
#[derive(Clone, Debug)]
pub struct FspProblem {
    /// Number of sites (vertices) in the lattice.
    pub n_sites: usize,
    /// Adjacency list: pairs of site indices.
    pub adjacency: Vec<(usize, usize)>,
    /// Optional edge signs (Z_2 labels). If absent, all edges are +1.
    pub edge_signs: Option<Vec<u8>>,
    /// Human-readable lattice name (e.g. "kagome", "square").
    pub lattice_name: String,
    /// Known symmetry group of the lattice (for orbit reduction).
    pub symmetry: Option<orbit_reduction::LatticeSymmetry>,
}

/// Classification result: the FSP dissolved into counting.
#[derive(Clone, Debug, PartialEq)]
pub enum FspClassification {
    /// H^1(G; Z_2) = 0 => sign-free. QMC is efficient.
    SignFree,
    /// H^1 != 0 => irreducible sign structure with known sector count.
    Classified {
        betti_1: usize,
        sign_sectors: u64,
        stoquastic_sectors: u64,
    },
    /// Sector-stoquastic: some sectors are sign-free.
    SectorStoquastic {
        betti_1: usize,
        sign_sectors: u64,
        free_sectors: u64,
    },
}

impl fmt::Display for FspClassification {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FspClassification::SignFree => write!(f, "SignFree (beta_1 = 0)"),
            FspClassification::Classified { betti_1, sign_sectors, stoquastic_sectors } => {
                write!(f, "Classified(beta_1={}, sectors={}, stoq={})",
                    betti_1, sign_sectors, stoquastic_sectors)
            }
            FspClassification::SectorStoquastic { betti_1, sign_sectors, free_sectors } => {
                write!(f, "SectorStoquastic(beta_1={}, sectors={}, free={})",
                    betti_1, sign_sectors, free_sectors)
            }
        }
    }
}

/// What the FSP looks like at a given altitude.
#[derive(Clone, Debug)]
pub struct FspView {
    /// The meta-level number (11..20).
    pub level: u8,
    /// The character guarding this gate.
    pub character: &'static str,
    /// One-line description of the FSP at this altitude.
    pub description: String,
    /// The reduction result, if computable at this level.
    pub classification: Option<FspClassification>,
}

/// A level in the Omniversal Ascent.
///
/// Each level is a category with adjunctions to its neighbors.
/// The free functor lifts UP (adds structure), the forgetful functor
/// projects DOWN (loses it). The monad T = R . L captures the gain.
pub trait AscentLevel {
    /// Objects in this category.
    type Object: Clone;

    /// The character guarding this gate.
    fn character() -> &'static str;

    /// The meta-level number.
    fn level() -> u8;

    /// What the FSP looks like at this altitude.
    fn fsp_description() -> &'static str;
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fsp_classification_display() {
        let sf = FspClassification::SignFree;
        assert!(format!("{}", sf).contains("SignFree"));

        let cl = FspClassification::Classified {
            betti_1: 2,
            sign_sectors: 4,
            stoquastic_sectors: 1,
        };
        assert!(format!("{}", cl).contains("beta_1=2"));
    }

    #[test]
    fn test_fsp_problem_clone() {
        let p = FspProblem {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            lattice_name: "square".into(),
            symmetry: None,
        };
        let p2 = p.clone();
        assert_eq!(p2.n_sites, 4);
        assert_eq!(p2.lattice_name, "square");
    }
}
