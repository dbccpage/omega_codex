//! # SBE Obstruction Bridge
//!
//! Bridges between Φ̂₁ / H¹ residuals and SBE collapse logic.
//!
//! Converts unresolved edges into obstruction residuals, exposes
//! H¹ obstruction signal, and feeds MCTS reward terms.

/// Obstruction bridge: aggregates structural residuals for SBE collapse detection.
#[derive(Debug, Clone)]
pub struct ObstructionBridge {
    /// Φ̂₁: the topological obstruction norm after lift/repair.
    pub phi_hat_1: f64,
    /// H¹ obstruction components per cycle basis element.
    pub h1_components: Vec<f64>,
    /// Unresolved edges: (src, dst, residual_weight).
    pub unresolved_edges: Vec<(String, String, f64)>,
}

impl ObstructionBridge {
    /// Build from Φ₁ analysis results.
    pub fn from_phi_analysis(phi: f64, h1: Vec<f64>, edges: Vec<(String, String, f64)>) -> Self {
        Self {
            phi_hat_1: phi,
            h1_components: h1,
            unresolved_edges: edges,
        }
    }

    /// Total H¹ obstruction magnitude: ||H¹||₁.
    pub fn h1_total(&self) -> f64 {
        self.h1_components.iter().map(|x| x.abs()).sum()
    }

    /// Is the obstruction discharged? (Φ̂₁ ≈ 0 and no H¹ residuals)
    pub fn is_discharged(&self, eps: f64) -> bool {
        self.phi_hat_1 < eps && self.h1_total() < eps
    }

    /// Compute MCTS reward term from obstruction descent.
    ///
    /// Reward = −Φ̂₁ − ||H¹||₁_penalty
    pub fn mcts_reward(&self) -> f64 {
        -self.phi_hat_1 - self.h1_total()
    }

    /// Number of unresolved edges (structural complexity indicator).
    pub fn unresolved_count(&self) -> usize {
        self.unresolved_edges.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_discharged_empty() {
        let ob = ObstructionBridge::from_phi_analysis(0.0, vec![], vec![]);
        assert!(ob.is_discharged(1e-8));
        assert_eq!(ob.unresolved_count(), 0);
    }

    #[test]
    fn test_obstructed() {
        let ob = ObstructionBridge::from_phi_analysis(
            0.5,
            vec![0.3, -0.2],
            vec![("A".into(), "B".into(), 0.5)],
        );
        assert!(!ob.is_discharged(1e-8));
        assert!((ob.h1_total() - 0.5).abs() < 1e-10);
        assert!(ob.mcts_reward() < 0.0);
    }
}
