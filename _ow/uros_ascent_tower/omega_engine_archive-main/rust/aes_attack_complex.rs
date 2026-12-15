// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033_2__aes_attack_complex.rs bytes=8589 sha256=551db0b663023ccf1a5f8b5378682ef7b803be47e667d34d002f9ee51c70397e
//! --- yaml
//! title: aes_attack_complex
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Simplicial Cohomology applied to AES
//! substrate: Rust
//! ---
//! # L033_2 — AES Attack Complex with h=2
//!
//! Models the AES security structure as a simplicial complex where the first
//! Betti number beta_1 = 2. The two independent cycles correspond to:
//!
//!   Cycle 1 (Confusion): The S-box non-linearity barrier.
//!     - The S-box uses GF(2^8) inversion (algebraic degree 7).
//!     - Linear/affine approximations cannot capture its behavior.
//!     - This creates one independent "hole" in the attack surface.
//!
//!   Cycle 2 (Diffusion): The MixColumns mixing barrier.
//!     - MixColumns ensures each output byte depends on all input bytes.
//!     - Differential characteristics cannot propagate locally.
//!     - This creates a second independent "hole" in the attack surface.
//!
//! The topological model is a **wedge of two circles** (S^1 v S^1):
//! two independent loops sharing a single base point. This gives
//! beta_1 = 2, meaning both barriers must be breached independently.
//!
//! Contrast with RSA (L038_1) where h=1: a single factorization cycle.
//!
//! Tower bridges:
//!   down -> L033_1 (GF(2^8) arithmetic: S-box operates here)
//!   down -> L033 (Galois theory: automorphism group structure)
//!   down -> L028 (coboundary engine: Betti number computation)
//!   up   -> L092 (modern cryptography: security assessment)

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

/// The AES attack complex: a 1-dimensional simplicial complex (graph)
/// whose topology captures the two independent security barriers.
///
/// Modeled as a wedge sum S^1 v S^1 (bouquet of two circles).
#[derive(Debug, Clone)]
pub struct AesAttackComplex {
    /// 0-simplices: security states
    pub vertices: Vec<Simplex>,
    /// 1-simplices: attack transition edges
    pub edges: Vec<Simplex>,
}

/// AES security barrier type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AesBarrier {
    /// Confusion: S-box non-linearity
    Confusion,
    /// Diffusion: MixColumns mixing
    Diffusion,
}

/// Result of AES homological security analysis.
#[derive(Debug, Clone)]
pub struct AesSecurityAnalysis {
    /// First Betti number: number of independent barriers
    pub betti_1: usize,
    /// Number of independent confusion cycles
    pub confusion_cycles: usize,
    /// Number of independent diffusion cycles
    pub diffusion_cycles: usize,
    /// True if h >= 2 (both barriers present)
    pub is_secure: bool,
    /// delta_0 rank (= |V| - components)
    pub delta_0_rank: usize,
}

impl AesAttackComplex {
    /// Construct the standard AES attack complex.
    ///
    /// Models two independent barriers as a wedge of two circles:
    ///
    /// ```text
    ///     1 --- 2          Confusion cycle: 0 -> 1 -> 2 -> 0
    ///      \   /           Diffusion cycle: 0 -> 3 -> 4 -> 0
    ///       \ /
    ///        0             Shared vertex: the "entry point" (plaintext)
    ///       / \
    ///      /   \
    ///     3 --- 4
    /// ```
    ///
    /// Vertices: 5 (base + 2 per barrier)
    /// Edges: 6 (3 per cycle)
    /// beta_1 = |E| - |V| + components = 6 - 5 + 1 = 2
    pub fn standard() -> Self {
        Self {
            vertices: vec![vec![0], vec![1], vec![2], vec![3], vec![4]],
            edges: vec![
                // Confusion cycle: 0 -> 1 -> 2 -> 0
                vec![0, 1],
                vec![1, 2],
                vec![0, 2],
                // Diffusion cycle: 0 -> 3 -> 4 -> 0
                vec![0, 3],
                vec![3, 4],
                vec![0, 4],
            ],
        }
    }

    /// Construct an attack complex with n independent barriers.
    ///
    /// Each barrier contributes one cycle (triangle), all sharing vertex 0.
    /// For n barriers: |V| = 2n+1, |E| = 3n, beta_1 = 3n - (2n+1) + 1 = n.
    pub fn with_barriers(n: usize) -> Self {
        let mut vertices: Vec<Simplex> = vec![vec![0]]; // base vertex
        let mut edges = Vec::new();

        for i in 0..n {
            let v1 = 2 * i + 1;
            let v2 = 2 * i + 2;
            vertices.push(vec![v1]);
            vertices.push(vec![v2]);
            // Triangle: 0 -> v1 -> v2 -> 0
            edges.push(vec![0, v1]);
            edges.push(vec![v1, v2]);
            edges.push(vec![0, v2]);
        }

        Self { vertices, edges }
    }

    /// Compute the first Betti number of this attack complex.
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    /// Full security analysis of the AES attack complex.
    pub fn analyze(&self) -> AesSecurityAnalysis {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d0_rank = crate::ascent::algebra::lambdas::l028::coboundary::compute_rank(&d0, 1e-10);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        let b1 = betti_number(&d1, Some(&d0));

        // In the standard model: first half of cycles = confusion, second = diffusion
        // For general n barriers, we split evenly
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

    // Compare security levels between two ciphers by their h-values.
    //
    // Returns (h_self, h_other, is_self_stronger).
    // pub fn compare_security(&self, other: &Self) -> (usize, usize, bool) {
    //     let h_self = self.betti_1();
    //     let h_other = other.betti_1();
    //     (h_self, h_other, h_self > h_other)
    // }
}

#[cfg(test)]
mod tests {
    use super::*;
    // use crate::ascent::algebra::lambdas::l038_1::factorization_complex::RsaAttackComplex;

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
        // For n barriers: beta_1 = n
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

    // #[test]
    // fn test_aes_stronger_than_rsa() {
    //     let aes = AesAttackComplex::standard();
    //     let rsa = RsaAttackComplex::standard();
    //
    //     let h_aes = aes.betti_1();
    //     let h_rsa = rsa.betti_1();
    //
    //     assert_eq!(h_aes, 2);
    //     assert_eq!(h_rsa, 1);
    //     assert!(h_aes > h_rsa, "AES (h=2) must be topologically stronger than RSA (h=1)");
    // }

    #[test]
    fn test_zero_barriers() {
        let complex = AesAttackComplex::with_barriers(0);
        assert_eq!(
            complex.betti_1(),
            0,
            "No barriers gives h=0 (trivially breakable)"
        );
    }

    // #[test]
    // fn test_compare_security() {
    //     let aes = AesAttackComplex::standard();
    //     let rsa_complex = AesAttackComplex::with_barriers(1); // h=1, like RSA
    //     let (h_aes, h_rsa, aes_stronger) = aes.compare_security(&rsa_complex);
    //     assert_eq!(h_aes, 2);
    //     assert_eq!(h_rsa, 1);
    //     assert!(aes_stronger);
    // }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033_2__aes_attack_complex.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__aes_attack_complex.rs bytes=3843 sha256=2ae6712840d0383bf439cce8e75002384bccb5716be809d41d3b45dc6df44930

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__aes_attack_complex.rs
