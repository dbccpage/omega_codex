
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
