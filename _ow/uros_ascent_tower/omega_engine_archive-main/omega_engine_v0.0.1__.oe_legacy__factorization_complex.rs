
use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct RsaAttackComplex {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactorizationClass {
    Trivial,
    SingleCycle,
}

#[derive(Debug, Clone)]
pub struct FactorizationAnalysis {
    pub betti_1: usize,
    pub classification: FactorizationClass,
    pub delta_0_rank: usize,
    pub n_vertices: usize,
    pub n_edges: usize,
}

impl RsaAttackComplex {
    pub fn standard() -> Self {
        Self {
            vertices: vec![vec![0], vec![1], vec![2]],
            edges: vec![
                vec![0, 1], // N -> p: searching for first factor
                vec![0, 2], // N -> q: searching for second factor
                vec![1, 2], // p*q = N: the algebraic constraint
            ],
        }
    }

    pub fn multi_prime(num_factors: usize) -> Self {
        let n_verts = num_factors + 1; // N + each factor
        let vertices: Vec<Simplex> = (0..n_verts).map(|i| vec![i]).collect();

        let mut edges = Vec::new();
        for i in 1..n_verts {
            edges.push(vec![0, i]);
        }
        for i in 1..n_verts {
            for j in (i + 1)..n_verts {
                edges.push(vec![i, j]);
            }
        }

        Self { vertices, edges }
    }

    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    pub fn analyze(&self) -> FactorizationAnalysis {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d0_rank = crate::ascent::algebra::lambdas::l028::coboundary::compute_rank(&d0, 1e-10);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        let b1 = betti_number(&d1, Some(&d0));

        let classification = match b1 {
            0 => FactorizationClass::Trivial,
            _ => FactorizationClass::SingleCycle,
        };

        FactorizationAnalysis {
            betti_1: b1,
            classification,
            delta_0_rank: d0_rank,
            n_vertices: self.vertices.len(),
            n_edges: self.edges.len(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_standard_rsa_h1_equals_one() {
        let complex = RsaAttackComplex::standard();
        let b1 = complex.betti_1();
        assert_eq!(
            b1, 1,
            "RSA attack complex must have h=1 (single factorization cycle)"
        );
    }

    #[test]
    fn test_standard_rsa_analysis() {
        let analysis = RsaAttackComplex::standard().analyze();
        assert_eq!(analysis.betti_1, 1);
        assert_eq!(analysis.classification, FactorizationClass::SingleCycle);
        assert_eq!(analysis.n_vertices, 3);
        assert_eq!(analysis.n_edges, 3);
        assert_eq!(analysis.delta_0_rank, 2);
    }

    #[test]
    fn test_multi_prime_two_factors() {
        let complex = RsaAttackComplex::multi_prime(2);
        assert_eq!(complex.betti_1(), 1);
    }

    #[test]
    fn test_multi_prime_three_factors() {
        let complex = RsaAttackComplex::multi_prime(3);
        assert_eq!(
            complex.betti_1(),
            3,
            "Three-prime RSA has h=3: three independent factorization cycles"
        );
    }

    #[test]
    fn test_multi_prime_betti_formula() {
        for k in 2..=5 {
            let complex = RsaAttackComplex::multi_prime(k);
            let expected = k * (k - 1) / 2;
            assert_eq!(
                complex.betti_1(),
                expected,
                "Multi-prime RSA with k={} factors should have h={}",
                k,
                expected
            );
        }
    }

    #[test]
    fn test_single_factor_trivial() {
        let complex = RsaAttackComplex::multi_prime(1);
        assert_eq!(
            complex.betti_1(),
            0,
            "Single-factor is trivially factorable: h=0"
        );
    }
}
