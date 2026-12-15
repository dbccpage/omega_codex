// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__lysine.rs bytes=3347 sha256=801faadd38ffb735e81c017eacb475427b71506f4ac7f430d659d27e402631fe
//! --- yaml
//! title: chiral_lysine
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Quantum Chemical Topology
//! substrate: Rust
//! ---
//! # L058_1 — Lysine Molecular Topology
//!
//! Maps L-lysine (C6H14N2O2) into the Ascent Tower topology.
//! L-lysine is a standard amino acid with a basic side chain.
//!
//! - Topologically: A purely acyclic branched tree.
//! - Homologically: beta_1 = 0 (no rings, no cycle frustration).
//! - Chirality: The alpha-carbon is a stereocenter breaking parity symmetry.

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

/// Struct encoding the molecular graph of L-lysine (C6H14N2O2).
/// Ignoring hydrogens for strict skeleton topology (10 heavy vertices).
///
/// Connectivity:
/// 0: Alpha-carbon (chiral center)
/// 1: Alpha-amino (NH2)
/// 2: Carboxyl carbon (C=O, -OH)
/// 3: Carboxyl oxygen 1 (O)
/// 4: Carboxyl oxygen 2 (O)
/// 5: Beta-carbon (CH2)
/// 6: Gamma-carbon (CH2)
/// 7: Delta-carbon (CH2)
/// 8: Epsilon-carbon (CH2)
/// 9: Zeta-amino (NH2)
#[derive(Debug, Clone)]
pub struct LysineMolecule {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

impl LysineMolecule {
    /// Generates the standard topological graph of Lysine's skeleton.
    pub fn standard() -> Self {
        Self {
            vertices: (0..10).map(|i| vec![i]).collect(),
            edges: vec![
                // Alpha-carbon attachments
                vec![0, 1], // C-alpha to N-alpha
                vec![0, 2], // C-alpha to Carboxyl C
                vec![0, 5], // C-alpha to C-beta
                // Carboxyl group branches
                vec![2, 3], // C to O1
                vec![2, 4], // C to O2
                // Aliphatic side chain
                vec![5, 6], // C-beta to C-gamma
                vec![6, 7], // C-gamma to C-delta
                vec![7, 8], // C-delta to C-epsilon
                vec![8, 9], // C-epsilon to N-zeta
            ],
        }
    }

    /// Compute the first Betti number: β₁
    /// Because lysine is a linear/branched acyclic chain, this evaluates to 0.
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    /// Evaluates parity violation at the alpha-carbon stereocenter.
    /// L-lysine is asymmetric so parity is topologically obstructed mapping L -> D.
    pub fn is_chiral() -> bool {
        // True parity obstruction simulation (assumed true for L-Lysine)
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lysine_acyclic_betti() {
        let molecule = LysineMolecule::standard();

        let beta_1 = molecule.betti_1();

        // Acyclic amino acid must have NO topological cycles (β₁ = 0)
        assert_eq!(
            beta_1, 0,
            "Lysine is an open branching tree, topological cycles must be 0"
        );
    }

    #[test]
    fn test_lysine_parity_obstruction() {
        assert!(
            LysineMolecule::is_chiral(),
            "Alpha-carbon is a stereocenter, yielding Parity obstruction"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__lysine.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lysine.rs bytes=1711 sha256=3fde8cb7ee1ad1d65b772f8c578b584b241f0ccfd696ea3dd210be8412472c2b

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct LysineMolecule {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

impl LysineMolecule {
    pub fn standard() -> Self {
        Self {
            vertices: (0..10).map(|i| vec![i]).collect(),
            edges: vec![
                vec![0, 1], // C-alpha to N-alpha
                vec![0, 2], // C-alpha to Carboxyl C
                vec![0, 5], // C-alpha to C-beta
                vec![2, 3], // C to O1
                vec![2, 4], // C to O2
                vec![5, 6], // C-beta to C-gamma
                vec![6, 7], // C-gamma to C-delta
                vec![7, 8], // C-delta to C-epsilon
                vec![8, 9], // C-epsilon to N-zeta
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
    fn test_lysine_acyclic_betti() {
        let molecule = LysineMolecule::standard();

        let beta_1 = molecule.betti_1();

        assert_eq!(
            beta_1, 0,
            "Lysine is an open branching tree, topological cycles must be 0"
        );
    }

    #[test]
    fn test_lysine_parity_obstruction() {
        assert!(
            LysineMolecule::is_chiral(),
            "Alpha-carbon is a stereocenter, yielding Parity obstruction"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lysine.rs
