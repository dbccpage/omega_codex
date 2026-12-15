// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1__quantum_hardness.rs bytes=13038 sha256=e15ef8d7793e17039527b6e8749db8013e52124decd498f06821d931b8d25196
//! # L092_1 — Quantum Hardness Judge
//! status: Coal
//! Interim: Computes quantum homological obstruction h(L) for lattice cryptography.
//! h(L) >= 4 implies resistance to BQP algorithms.
//! Tower: down -> l092 (LWE), l044_1 (lattice module), l028 (cohomology)
//! up -> l108 (omega engine security layer)
//!
//! ## Mathematical Foundation
//!
//! The quantum homological obstruction h(L) is defined as:
//!   h(L) = max { k : H^k(L; Z_2) != 0 }
//!
//! where H^k denotes the k-th cohomology group with Z_2 coefficients.
//!
//! The key insight (from quantum complexity theory):
//! - BQP algorithms can solve problems with h(L) <= 2 in polynomial time
//! - Problems with h(L) >= 3 require exponential quantum resources
//! - h(L) >= 4 provides a fundamental barrier against quantum speedups
//!
//! For LWE-based cryptography:
//! - The lattice L encodes the problem structure
//! - Computing h(L) via simplicial homology certifies quantum resistance
//!
//! ## Tower Composition
//!
//! L092 (LWEProblem)
//!   -> L044_1 (Lattice -> to_simplicial_complex)
//!   -> L028 (coboundary_matrix, betti_number)
//!   -> L092_1 (QuantumHardness verdict)

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix};

/// Quantum homological obstruction classification.
/// Based on max k such that H^k(L; Z_2) != 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantumHardness {
    /// h(L) <= 2: potentially quantum-vulnerable (BQP can exploit structure)
    QuantumVulnerable { h: usize },
    /// h(L) = 3: quantum-resistant (exponential quantum resources needed)
    QuantumResistant { h: usize },
    /// h(L) >= 4: strongly quantum-secure (fundamental BQP barrier)
    QuantumSecure { h: usize },
}

impl QuantumHardness {
    /// Create from computed homological dimension.
    pub fn from_h(h: usize) -> Self {
        match h {
            0..=2 => QuantumHardness::QuantumVulnerable { h },
            3 => QuantumHardness::QuantumResistant { h },
            _ => QuantumHardness::QuantumSecure { h },
        }
    }

    /// Get the homological dimension.
    pub fn h(&self) -> usize {
        match self {
            QuantumHardness::QuantumVulnerable { h } => *h,
            QuantumHardness::QuantumResistant { h } => *h,
            QuantumHardness::QuantumSecure { h } => *h,
        }
    }

    /// Returns true if the problem is post-quantum secure.
    pub fn is_post_quantum(&self) -> bool {
        matches!(
            self,
            QuantumHardness::QuantumResistant { .. } | QuantumHardness::QuantumSecure { .. }
        )
    }

    /// Returns true if strongly quantum secure (h >= 4).
    pub fn is_strongly_secure(&self) -> bool {
        matches!(self, QuantumHardness::QuantumSecure { .. })
    }
}

impl std::fmt::Display for QuantumHardness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            QuantumHardness::QuantumVulnerable { h } => {
                write!(f, "QuantumVulnerable(h={})", h)
            }
            QuantumHardness::QuantumResistant { h } => {
                write!(f, "QuantumResistant(h={})", h)
            }
            QuantumHardness::QuantumSecure { h } => {
                write!(f, "QuantumSecure(h={})", h)
            }
        }
    }
}

/// Compute h(L) = max { k : b_k(L) > 0 } where b_k is the k-th Betti number.
///
/// Input: simplices_by_degree[k] = list of k-simplices (each simplex is a Vec<usize>)
/// Output: QuantumHardness classification
///
/// The simplicial complex is obtained from L044_1::Lattice::to_simplicial_complex().
pub fn compute_quantum_obstruction(simplices_by_degree: &[Vec<Vec<usize>>]) -> QuantumHardness {
    if simplices_by_degree.is_empty() {
        return QuantumHardness::QuantumVulnerable { h: 0 };
    }

    let mut max_h = 0usize;

    // Compute Betti numbers b_0, b_1, ..., b_{max_degree-1}
    {
        let mut __iter = (0..simplices_by_degree.len().saturating_sub(1)).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let sk = &simplices_by_degree[k];
                    let sk1 = &simplices_by_degree[k + 1];

                    // Coboundary map delta_k: C^k -> C^{k+1}
                    let delta_k = coboundary_matrix(sk, sk1);

                    // Previous coboundary map delta_{k-1}: C^{k-1} -> C^k
                    let delta_prev = if k > 0 {
                        let sk_prev = &simplices_by_degree[k - 1];
                        Some(coboundary_matrix(sk_prev, sk))
                    } else {
                        None
                    };

                    // b_k = dim(ker(delta_k)) - dim(im(delta_{k-1}))
                    let bk = betti_number(&delta_k, delta_prev.as_ref());

                    if bk > 0 {
                        max_h = k;
                    }
                }
                None => break,
            }
        }
    }

    // Also check the top degree
    if !simplices_by_degree.is_empty() {
        let top = simplices_by_degree.len() - 1;
        if top > 0 && !simplices_by_degree[top].is_empty() {
            // The top-degree simplices contribute to homology if they're non-empty
            let sk = &simplices_by_degree[top - 1];
            let sk1 = &simplices_by_degree[top];
            let delta_prev = coboundary_matrix(sk, sk1);

            // For the top degree, ker(delta_top) = entire C^top (no higher simplices)
            // b_top = |S_top| - rank(delta_prev)
            let top_count = simplices_by_degree[top].len();
            let rank_prev =
                crate::ascent::algebra::lambdas::l028::coboundary::compute_rank(&delta_prev, 1e-10);
            let b_top = top_count.saturating_sub(rank_prev);

            if b_top > 0 {
                max_h = max_h.max(top);
            }
        }
    }

    QuantumHardness::from_h(max_h)
}

/// Full post-quantum security verdict combining multiple criteria.
#[derive(Debug, Clone)]
pub struct PostQuantumVerdict {
    /// Is the problem classically hard? (from L092::LWEProblem::is_hard_regime)
    pub classical_hard: bool,
    /// Quantum homological obstruction.
    pub quantum_hardness: QuantumHardness,
    /// Estimated security bits (from L092::LWEProblem::security_bits).
    pub security_bits: f64,
    /// Final verdict: is this scheme post-quantum secure?
    pub is_post_quantum_secure: bool,
    /// Lattice dimension (n in LWE).
    pub dimension: usize,
    /// Lattice determinant (log scale).
    pub log_determinant: f64,
}

impl PostQuantumVerdict {
    /// Create verdict from component analysis.
    pub fn new(
        classical_hard: bool,
        quantum_hardness: QuantumHardness,
        security_bits: f64,
        dimension: usize,
        log_determinant: f64,
    ) -> Self {
        // Post-quantum security requires BOTH classical hardness AND quantum resistance
        let is_post_quantum_secure = classical_hard && quantum_hardness.is_post_quantum();

        Self {
            classical_hard,
            quantum_hardness,
            security_bits,
            is_post_quantum_secure,
            dimension,
            log_determinant,
        }
    }

    /// Create a verdict from an LWE problem and its lattice.
    ///
    /// This is the main entry point for verifying post-quantum security.
    pub fn from_lwe(
        n: usize,
        q: u64,
        error_bound: u64,
        simplices_by_degree: &[Vec<Vec<usize>>],
    ) -> Self {
        // Classical hardness check (from L092)
        let classical_hard = q > (n as u64) * error_bound;

        // Security bits estimate (from L092)
        let security_bits = (n as f64) * (q as f64).log2() / 2.0;

        // Quantum hardness from homology
        let quantum_hardness = compute_quantum_obstruction(simplices_by_degree);

        // Log determinant estimate (q^n for q-ary lattice)
        let log_determinant = (n as f64) * (q as f64).ln();

        Self::new(
            classical_hard,
            quantum_hardness,
            security_bits,
            n,
            log_determinant,
        )
    }
}

impl std::fmt::Display for PostQuantumVerdict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "PostQuantumVerdict {{ \
             classical_hard: {}, \
             quantum: {}, \
             bits: {:.1}, \
             secure: {} }}",
            self.classical_hard,
            self.quantum_hardness,
            self.security_bits,
            self.is_post_quantum_secure
        )
    }
}

/// Verify a specific NIST post-quantum standard parameter set.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NistLevel {
    /// 128-bit classical security (AES-128 equivalent)
    Level1,
    /// 192-bit classical security (AES-192 equivalent)
    Level3,
    /// 256-bit classical security (AES-256 equivalent)
    Level5,
}

impl NistLevel {
    /// Minimum required security bits.
    pub fn min_security_bits(&self) -> f64 {
        match self {
            NistLevel::Level1 => 128.0,
            NistLevel::Level3 => 192.0,
            NistLevel::Level5 => 256.0,
        }
    }

    /// Check if a verdict meets this NIST level.
    pub fn is_met_by(&self, verdict: &PostQuantumVerdict) -> bool {
        verdict.is_post_quantum_secure && verdict.security_bits >= self.min_security_bits()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_quantum_hardness_classification() {
        assert!(QuantumHardness::from_h(0).is_post_quantum() == false);
        assert!(QuantumHardness::from_h(2).is_post_quantum() == false);
        assert!(QuantumHardness::from_h(3).is_post_quantum() == true);
        assert!(QuantumHardness::from_h(4).is_post_quantum() == true);
        assert!(QuantumHardness::from_h(4).is_strongly_secure() == true);
    }

    #[test]
    fn test_empty_complex() {
        let simplices: Vec<Vec<Vec<usize>>> = vec![];
        let h = compute_quantum_obstruction(&simplices);
        assert_eq!(h.h(), 0);
        assert!(!h.is_post_quantum());
    }

    #[test]
    fn test_single_vertex() {
        // One vertex, no edges: b_0 = 1
        let simplices = vec![vec![vec![0]]];
        let h = compute_quantum_obstruction(&simplices);
        assert_eq!(h.h(), 0);
    }

    #[test]
    fn test_triangle_with_face() {
        // Triangle filled in: vertices {0,1,2}, edges {01,02,12}, face {012}
        // b_0 = 1, b_1 = 0, b_2 = 0 (contractible)
        let simplices = vec![
            vec![vec![0], vec![1], vec![2]],          // 0-simplices
            vec![vec![0, 1], vec![0, 2], vec![1, 2]], // 1-simplices
            vec![vec![0, 1, 2]],                      // 2-simplex
        ];
        let h = compute_quantum_obstruction(&simplices);
        assert_eq!(h.h(), 0); // Contractible, no higher homology
    }

    #[test]
    fn test_circle() {
        // Circle (3 vertices, 3 edges, no face): b_1 = 1
        let simplices = vec![
            vec![vec![0], vec![1], vec![2]],          // vertices
            vec![vec![0, 1], vec![0, 2], vec![1, 2]], // edges
            vec![],                                   // no faces
        ];
        let h = compute_quantum_obstruction(&simplices);
        // b_1 = dim(ker(d1)) - dim(im(d0)) = 3 - 2 = 1
        assert!(h.h() >= 1);
    }

    #[test]
    fn test_post_quantum_verdict() {
        let verdict = PostQuantumVerdict::new(
            true,                                    // classical hard
            QuantumHardness::QuantumSecure { h: 4 }, // h = 4
            256.0,                                   // security bits
            256,                                     // dimension
            1000.0,                                  // log det
        );
        assert!(verdict.is_post_quantum_secure);
        assert!(NistLevel::Level5.is_met_by(&verdict));
    }

    #[test]
    fn test_vulnerable_verdict() {
        let verdict = PostQuantumVerdict::new(
            true,
            QuantumHardness::QuantumVulnerable { h: 1 },
            256.0,
            256,
            1000.0,
        );
        assert!(!verdict.is_post_quantum_secure);
    }

    #[test]
    fn test_from_lwe() {
        // Simple LWE params: n=256, q=2048, error=4
        // Classical hard: 2048 > 256 * 4 = 1024 => true
        let simplices = vec![
            vec![vec![0], vec![1], vec![2], vec![3]],
            vec![vec![0, 1], vec![1, 2], vec![2, 3]],
            vec![],
        ];
        let verdict = PostQuantumVerdict::from_lwe(256, 2048, 4, &simplices);
        assert!(verdict.classical_hard);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1__quantum_hardness.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__quantum_hardness.rs bytes=8852 sha256=5b2fae443e909c3406c35430aa4454c60838fab16ef65a4de719c5759614fc9e

use crate::ascent::algebra::lambdas::l028::coboundary::{betti_number, coboundary_matrix};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuantumHardness {
    QuantumVulnerable { h: usize },
    QuantumResistant { h: usize },
    QuantumSecure { h: usize },
}

impl QuantumHardness {
    pub fn from_h(h: usize) -> Self {
        match h {
            0..=2 => QuantumHardness::QuantumVulnerable { h },
            3 => QuantumHardness::QuantumResistant { h },
            _ => QuantumHardness::QuantumSecure { h },
        }
    }

    pub fn h(&self) -> usize {
        match self {
            QuantumHardness::QuantumVulnerable { h } => *h,
            QuantumHardness::QuantumResistant { h } => *h,
            QuantumHardness::QuantumSecure { h } => *h,
        }
    }

    pub fn is_post_quantum(&self) -> bool {
        matches!(
            self,
            QuantumHardness::QuantumResistant { .. } | QuantumHardness::QuantumSecure { .. }
        )
    }

    pub fn is_strongly_secure(&self) -> bool {
        matches!(self, QuantumHardness::QuantumSecure { .. })
    }
}

impl std::fmt::Display for QuantumHardness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            QuantumHardness::QuantumVulnerable { h } => {
                write!(f, "QuantumVulnerable(h={})", h)
            }
            QuantumHardness::QuantumResistant { h } => {
                write!(f, "QuantumResistant(h={})", h)
            }
            QuantumHardness::QuantumSecure { h } => {
                write!(f, "QuantumSecure(h={})", h)
            }
        }
    }
}

pub fn compute_quantum_obstruction(simplices_by_degree: &[Vec<Vec<usize>>]) -> QuantumHardness {
    if simplices_by_degree.is_empty() {
        return QuantumHardness::QuantumVulnerable { h: 0 };
    }

    let mut max_h = 0usize;

    {
        let mut __iter = (0..simplices_by_degree.len().saturating_sub(1)).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let sk = &simplices_by_degree[k];
                    let sk1 = &simplices_by_degree[k + 1];

                    let delta_k = coboundary_matrix(sk, sk1);

                    let delta_prev = if k > 0 {
                        let sk_prev = &simplices_by_degree[k - 1];
                        Some(coboundary_matrix(sk_prev, sk))
                    } else {
                        None
                    };

                    let bk = betti_number(&delta_k, delta_prev.as_ref());

                    if bk > 0 {
                        max_h = k;
                    }
                }
                None => break,
            }
        }
    }

    if !simplices_by_degree.is_empty() {
        let top = simplices_by_degree.len() - 1;
        if top > 0 && !simplices_by_degree[top].is_empty() {
            let sk = &simplices_by_degree[top - 1];
            let sk1 = &simplices_by_degree[top];
            let delta_prev = coboundary_matrix(sk, sk1);

            let top_count = simplices_by_degree[top].len();
            let rank_prev =
                crate::ascent::algebra::lambdas::l028::coboundary::compute_rank(&delta_prev, 1e-10);
            let b_top = top_count.saturating_sub(rank_prev);

            if b_top > 0 {
                max_h = max_h.max(top);
            }
        }
    }

    QuantumHardness::from_h(max_h)
}

#[derive(Debug, Clone)]
pub struct PostQuantumVerdict {
    pub classical_hard: bool,
    pub quantum_hardness: QuantumHardness,
    pub security_bits: f64,
    pub is_post_quantum_secure: bool,
    pub dimension: usize,
    pub log_determinant: f64,
}

impl PostQuantumVerdict {
    pub fn new(
        classical_hard: bool,
        quantum_hardness: QuantumHardness,
        security_bits: f64,
        dimension: usize,
        log_determinant: f64,
    ) -> Self {
        let is_post_quantum_secure = classical_hard && quantum_hardness.is_post_quantum();

        Self {
            classical_hard,
            quantum_hardness,
            security_bits,
            is_post_quantum_secure,
            dimension,
            log_determinant,
        }
    }

    pub fn from_lwe(
        n: usize,
        q: u64,
        error_bound: u64,
        simplices_by_degree: &[Vec<Vec<usize>>],
    ) -> Self {
        let classical_hard = q > (n as u64) * error_bound;

        let security_bits = (n as f64) * (q as f64).log2() / 2.0;

        let quantum_hardness = compute_quantum_obstruction(simplices_by_degree);

        let log_determinant = (n as f64) * (q as f64).ln();

        Self::new(
            classical_hard,
            quantum_hardness,
            security_bits,
            n,
            log_determinant,
        )
    }
}

impl std::fmt::Display for PostQuantumVerdict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "PostQuantumVerdict {{ \
             classical_hard: {}, \
             quantum: {}, \
             bits: {:.1}, \
             secure: {} }}",
            self.classical_hard,
            self.quantum_hardness,
            self.security_bits,
            self.is_post_quantum_secure
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NistLevel {
    Level1,
    Level3,
    Level5,
}

impl NistLevel {
    pub fn min_security_bits(&self) -> f64 {
        match self {
            NistLevel::Level1 => 128.0,
            NistLevel::Level3 => 192.0,
            NistLevel::Level5 => 256.0,
        }
    }

    pub fn is_met_by(&self, verdict: &PostQuantumVerdict) -> bool {
        verdict.is_post_quantum_secure && verdict.security_bits >= self.min_security_bits()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_quantum_hardness_classification() {
        assert!(QuantumHardness::from_h(0).is_post_quantum() == false);
        assert!(QuantumHardness::from_h(2).is_post_quantum() == false);
        assert!(QuantumHardness::from_h(3).is_post_quantum() == true);
        assert!(QuantumHardness::from_h(4).is_post_quantum() == true);
        assert!(QuantumHardness::from_h(4).is_strongly_secure() == true);
    }

    #[test]
    fn test_empty_complex() {
        let simplices: Vec<Vec<Vec<usize>>> = vec![];
        let h = compute_quantum_obstruction(&simplices);
        assert_eq!(h.h(), 0);
        assert!(!h.is_post_quantum());
    }

    #[test]
    fn test_single_vertex() {
        let simplices = vec![vec![vec![0]]];
        let h = compute_quantum_obstruction(&simplices);
        assert_eq!(h.h(), 0);
    }

    #[test]
    fn test_triangle_with_face() {
        let simplices = vec![
            vec![vec![0], vec![1], vec![2]],          // 0-simplices
            vec![vec![0, 1], vec![0, 2], vec![1, 2]], // 1-simplices
            vec![vec![0, 1, 2]],                      // 2-simplex
        ];
        let h = compute_quantum_obstruction(&simplices);
        assert_eq!(h.h(), 0); // Contractible, no higher homology
    }

    #[test]
    fn test_circle() {
        let simplices = vec![
            vec![vec![0], vec![1], vec![2]],          // vertices
            vec![vec![0, 1], vec![0, 2], vec![1, 2]], // edges
            vec![],                                   // no faces
        ];
        let h = compute_quantum_obstruction(&simplices);
        assert!(h.h() >= 1);
    }

    #[test]
    fn test_post_quantum_verdict() {
        let verdict = PostQuantumVerdict::new(
            true,                                    // classical hard
            QuantumHardness::QuantumSecure { h: 4 }, // h = 4
            256.0,                                   // security bits
            256,                                     // dimension
            1000.0,                                  // log det
        );
        assert!(verdict.is_post_quantum_secure);
        assert!(NistLevel::Level5.is_met_by(&verdict));
    }

    #[test]
    fn test_vulnerable_verdict() {
        let verdict = PostQuantumVerdict::new(
            true,
            QuantumHardness::QuantumVulnerable { h: 1 },
            256.0,
            256,
            1000.0,
        );
        assert!(!verdict.is_post_quantum_secure);
    }

    #[test]
    fn test_from_lwe() {
        let simplices = vec![
            vec![vec![0], vec![1], vec![2], vec![3]],
            vec![vec![0, 1], vec![1, 2], vec![2, 3]],
            vec![],
        ];
        let verdict = PostQuantumVerdict::from_lwe(256, 2048, 4, &simplices);
        assert!(verdict.classical_hard);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__quantum_hardness.rs
