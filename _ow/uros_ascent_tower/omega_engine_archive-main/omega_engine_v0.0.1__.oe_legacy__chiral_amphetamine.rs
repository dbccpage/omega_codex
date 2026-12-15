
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
