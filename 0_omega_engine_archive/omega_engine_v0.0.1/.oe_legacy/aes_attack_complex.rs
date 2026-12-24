
use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct AesAttackComplex {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AesBarrier {
    Confusion,
    Diffusion,
}

#[derive(Debug, Clone)]
pub struct AesSecurityAnalysis {
    pub betti_1: usize,
    pub confusion_cycles: usize,
    pub diffusion_cycles: usize,
    pub is_secure: bool,
    pub delta_0_rank: usize,
}

impl AesAttackComplex {
    pub fn standard() -> Self {
        Self {
            vertices: vec![vec![0], vec![1], vec![2], vec![3], vec![4]],
            edges: vec![
                vec![0, 1],
                vec![1, 2],
                vec![0, 2],
                vec![0, 3],
                vec![3, 4],
                vec![0, 4],
            ],
        }
    }

    pub fn with_barriers(n: usize) -> Self {
        let mut vertices: Vec<Simplex> = vec![vec![0]]; // base vertex
        let mut edges = Vec::new();

        for i in 0..n {
            let v1 = 2 * i + 1;
            let v2 = 2 * i + 2;
            vertices.push(vec![v1]);
            vertices.push(vec![v2]);
            edges.push(vec![0, v1]);
            edges.push(vec![v1, v2]);
            edges.push(vec![0, v2]);
        }

        Self { vertices, edges }
    }

    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    pub fn analyze(&self) -> AesSecurityAnalysis {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d0_rank = crate::ascent::algebra::lambdas::l028::coboundary::compute_rank(&d0, 1e-10);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        let b1 = betti_number(&d1, Some(&d0));

        let confusion_cycles = (b1 + 1) / 2;
        let diffusion_cycles = b1 / 2;

        AesSecurityAnalysis {
            betti_1: b1,
            confusion_cycles,
            diffusion_cycles,
            is_secure: b1 >= 2,
            delta_0_rank: d0_rank,
        }
    }

}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_aes_standard_h1_equals_two() {
        let complex = AesAttackComplex::standard();
        let b1 = complex.betti_1();
        assert_eq!(
            b1, 2,
            "AES attack complex must have h=2 (confusion + diffusion)"
        );
    }

    #[test]
    fn test_aes_analysis() {
        let analysis = AesAttackComplex::standard().analyze();
        assert_eq!(analysis.betti_1, 2);
        assert!(analysis.is_secure, "AES with h=2 is secure");
        assert_eq!(analysis.confusion_cycles + analysis.diffusion_cycles, 2);
    }

    #[test]
    fn test_single_barrier_insecure() {
        let complex = AesAttackComplex::with_barriers(1);
        let analysis = complex.analyze();
        assert_eq!(analysis.betti_1, 1, "Single barrier gives h=1");
        assert!(!analysis.is_secure, "Single barrier is not AES-secure");
    }

    #[test]
    fn test_n_barriers_formula() {
        for n in 1..=5 {
            let complex = AesAttackComplex::with_barriers(n);
            assert_eq!(
                complex.betti_1(),
                n,
                "Complex with {} barriers must have h={}",
                n,
                n
            );
        }
    }

    #[test]
    fn test_zero_barriers() {
        let complex = AesAttackComplex::with_barriers(0);
        assert_eq!(
            complex.betti_1(),
            0,
            "No barriers gives h=0 (trivially breakable)"
        );
    }

}
