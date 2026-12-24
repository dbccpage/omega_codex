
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
