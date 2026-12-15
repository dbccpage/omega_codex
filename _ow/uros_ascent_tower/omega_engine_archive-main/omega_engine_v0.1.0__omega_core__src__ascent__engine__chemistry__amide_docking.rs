//! --- yaml
//! title: amide_docking
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Operadic Molecular Bonding
//! substrate: Rust
//! ---
//! # Amide Docking Engine
//!
//! Evaluates the topological synthesis of the Lisdexamfetamine prodrug by
//! fusing D-amphetamine and L-lysine (PubChem CID: 11597698).
//!
//! Rather than treating the chemical graph probabilistically, the engine
//! forms the amide peptide linkage via discrete coboundary dehydration.
use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use crate::ascent::algebra::lambdas::l058_1::chiral_amphetamine::AmphetamineMolecule;
use crate::ascent::algebra::lambdas::l058_1::lysine::LysineMolecule;
use nalgebra::DMatrix;

/// Resulting static tensor structure of Lisdexamfetamine
#[derive(Debug, Clone)]
pub struct LisdexamfetamineMolecule {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

impl LisdexamfetamineMolecule {
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }
}

/// The docking engine algorithm that biologically fuses Amphetamine and Lysine
pub struct MolecularDockingEngine;

impl MolecularDockingEngine {
    /// Simulates the specific peptide bond condensation forming Lisdexamfetamine.
    /// PubChem Reference: https://pubchem.ncbi.nlm.nih.gov/#query=Lisdexamfetamine
    ///
    /// 1. Take Amphetamine graph (10 heavy vertices).
    /// 2. Take Lysine graph (10 heavy vertices), shift indices by +10.
    /// 3. Dehydrate: Strip 1 oxygen (Lysine vertex 4, natively O2).
    /// 4. Bond: Add new edge connecting Amphetamine Amine N (Node 9)
    ///    to Lysine Carboxyl C (Node 12).
    pub fn synthesize_lisdexamfetamine(
        amphetamine: &AmphetamineMolecule,
        lysine: &LysineMolecule,
    ) -> LisdexamfetamineMolecule {
        let mut new_vertices = amphetamine.vertices.clone();
        let mut new_edges = amphetamine.edges.clone();

        // Add Lysine vertices shifted by 10 (omitting vertex 4: Dehydration/O2 removed)
        for v in &lysine.vertices {
            if v[0] != 4 {
                new_vertices.push(vec![v[0] + 10]);
            }
        }

        // Add Lysine edges shifted by 10 (filter out any edge that connected to vertex 4)
        for e in &lysine.edges {
            if e[0] != 4 && e[1] != 4 {
                new_edges.push(vec![e[0] + 10, e[1] + 10]);
            }
        }

        // Form the Peptide/Amide bond (Amphetamine N_9 attached to Lysine C_12)
        new_edges.push(vec![9, 12]);

        LisdexamfetamineMolecule {
            vertices: new_vertices,
            edges: new_edges,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lisdexamfetamine_synthesis() {
        let amph = AmphetamineMolecule::standard();
        let lys = LysineMolecule::standard();

        let prodrug = MolecularDockingEngine::synthesize_lisdexamfetamine(&amph, &lys);

        // Ensure 19 skeletal atoms remained after dehydration (10 + 10 - 1)
        assert_eq!(
            prodrug.vertices.len(),
            19,
            "Lisdexamfetamine skeleton must have exactly 19 heavy atoms."
        );

        // Verify topology: Should inherit β₁ = 1 solely from Amphetamine's aromatic ring.
        // The newly formed peptide chain is structurally acyclic.
        assert_eq!(
            prodrug.betti_1(),
            1,
            "Prodrug must maintain the single aromatic ring invariant."
        );
    }
}
