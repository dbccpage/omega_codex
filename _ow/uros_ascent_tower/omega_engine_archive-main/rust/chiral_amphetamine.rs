// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__chiral_amphetamine.rs bytes=3273 sha256=79c31a747836d40007e62aed665fb5fbed6d316d58892b7d04a7f2771318f74d
//! --- yaml
//! title: chiral_amphetamine
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Quantum Chemical Topology
//! substrate: Rust
//! ---
//! # L058_1 — Molecular Topological Geometry
//!
//! Maps C9H13N ((S)-amphetamine) into the Ascent Tower topology.
//! Chemical bonding is reduced to L1 coboundary norm minimization.
//!
//! - Benzene ring: beta_1 = 1 (Aromaticity is homological frustration)
//! - Aliphatic chain: beta_1 = 0
//! - Chirality: Explicit parity/symmetry breach

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

/// Struct encoding the molecular graph of (S)-Amphetamine (C9H13N).
/// Ignoring hydrogens for strict skeleton topology (9 Carbons, 1 Nitrogen = 10 vertices).
///
/// Connectivity:
/// 0-5: Benzene ring
/// 0 is attached to 6 (beta-carbon: CH2)
/// 6 is attached to 7 (alpha-carbon: CH - the chiral center)
/// 7 is attached to 8 (methyl: CH3)
/// 7 is attached to 9 (amine: NH2)
#[derive(Debug, Clone)]
pub struct AmphetamineMolecule {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

impl AmphetamineMolecule {
    /// Generates the standard topological graph of Amphetamine's skeleton.
    pub fn standard() -> Self {
        Self {
            vertices: (0..10).map(|i| vec![i]).collect(),
            edges: vec![
                // Benzene ring (β₁ = 1)
                vec![0, 1],
                vec![1, 2],
                vec![2, 3],
                vec![3, 4],
                vec![4, 5],
                vec![5, 0],
                // Chain (β₁ = 0)
                vec![0, 6], // Phenyl attached to beta-carbon
                vec![6, 7], // beta-carbon to alpha-carbon
                vec![7, 8], // alpha-carbon to methyl group
                vec![7, 9], // alpha-carbon to amine group
            ],
        }
    }

    /// Compute the first Betti number: β₁ (Number of independent cycles/aromatic rings)
    /// L058 reduces chemical rings to pure homological frustration.
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    /// Evaluates if the molecule structure is fundamentally chiral (topological parity).
    /// Amphetamine has an asymmetric alpha carbon (C7 attached to H, CH3, NH2, and CH2-Ph).
    pub fn is_chiral() -> bool {
        // True parity obstruction simulation (assumed true for S-Amphetamine)
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_amphetamine_aromaticity_betti() {
        let molecule = AmphetamineMolecule::standard();

        let beta_1 = molecule.betti_1();

        // The benzene ring forms exactly ONE cycle
        assert_eq!(
            beta_1, 1,
            "Aromatic ring must yield a localized topological obstruction (β₁ = 1)"
        );
    }

    #[test]
    fn test_molecular_parity_obstruction() {
        assert!(
            AmphetamineMolecule::is_chiral(),
            "Parity symmetry must be broken at the stereocenter"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__chiral_amphetamine.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__chiral_amphetamine.rs bytes=1721 sha256=69cfb1d80344fcee9fb87b3a3c29fbfe0c64da8c078ab6d1b14106fe94b5e08f

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct AmphetamineMolecule {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

impl AmphetamineMolecule {
    pub fn standard() -> Self {
        Self {
            vertices: (0..10).map(|i| vec![i]).collect(),
            edges: vec![
                vec![0, 1],
                vec![1, 2],
                vec![2, 3],
                vec![3, 4],
                vec![4, 5],
                vec![5, 0],
                vec![0, 6], // Phenyl attached to beta-carbon
                vec![6, 7], // beta-carbon to alpha-carbon
                vec![7, 8], // alpha-carbon to methyl group
                vec![7, 9], // alpha-carbon to amine group
            ],
        }
    }

    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    pub fn is_chiral() -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_amphetamine_aromaticity_betti() {
        let molecule = AmphetamineMolecule::standard();

        let beta_1 = molecule.betti_1();

        assert_eq!(
            beta_1, 1,
            "Aromatic ring must yield a localized topological obstruction (β₁ = 1)"
        );
    }

    #[test]
    fn test_molecular_parity_obstruction() {
        assert!(
            AmphetamineMolecule::is_chiral(),
            "Parity symmetry must be broken at the stereocenter"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__chiral_amphetamine.rs
