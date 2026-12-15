//! # SBE Collapse Detector
//!
//! Detects when a candidate reasoning state has reached terminal
//! crystallization: the point where ||δσ||₁ = 0 (coboundary closure).
//!
//! SBE accepts a branch only when:
//!   1. valid_density_state = true
//!   2. Φ̂₁ decreases or reaches zero
//!   3. H¹ obstruction is absent or discharged
//!   4. ||δσ||₁ = 0

use crate::obstruction_engine::types::sbe::obstruction::ObstructionBridge;

/// Terminal condition tolerance: ||δσ||₁ < this → collapsed.
pub const COLLAPSE_TOLERANCE: f64 = 1e-8;

/// Collapse verdict for a candidate branch state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollapseVerdict {
    /// Branch still has unresolved coboundary residual.
    Open,
    /// Branch has reached ||δσ||₁ = 0 — eligible for crystallization.
    Collapsed,
    /// Density state is invalid (non-PSD or non-normalized).
    Invalid,
}

/// Result of a collapse detection check.
#[derive(Debug, Clone)]
pub struct CollapseResult {
    /// The coboundary residual: ||δσ||₁.
    pub delta_sigma_l1: f64,
    /// Is the branch terminal?
    pub is_terminal: bool,
    /// Is the density state physically valid?
    pub is_valid_density: bool,
    /// Collapse verdict.
    pub verdict: CollapseVerdict,
    /// Optional Φ̂₁ at this branch.
    pub phi_hat_1: Option<f64>,
}

/// Collapse detector: checks ||δσ||₁ = 0 terminal condition.
pub struct CollapseDetector;

impl CollapseDetector {
    /// Evaluate whether a branch has reached terminal collapse.
    ///
    /// # Arguments
    /// * `obstruction` — The obstruction bridge from Φ₁ analysis.
    /// * `purity` — The density matrix purity (must be in [0,1]).
    /// * `entropy_bits` — The entropy in bits (must be finite and ≥ 0).
    pub fn evaluate(
        obstruction: &ObstructionBridge,
        purity: f64,
        entropy_bits: f64,
    ) -> CollapseResult {
        // Validate density state
        let is_valid_density = purity >= 0.0
            && purity <= 1.0 + 1e-10
            && entropy_bits.is_finite()
            && entropy_bits >= -1e-10;

        // Compute coboundary residual
        let delta_sigma_l1 = obstruction.phi_hat_1 + obstruction.h1_total();

        // Terminal condition: ||δσ||₁ = 0
        let is_terminal = delta_sigma_l1 < COLLAPSE_TOLERANCE && is_valid_density;

        let verdict = if !is_valid_density {
            CollapseVerdict::Invalid
        } else if is_terminal {
            CollapseVerdict::Collapsed
        } else {
            CollapseVerdict::Open
        };

        CollapseResult {
            delta_sigma_l1,
            is_terminal,
            is_valid_density,
            verdict,
            phi_hat_1: Some(obstruction.phi_hat_1),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_collapsed_state() {
        let ob = ObstructionBridge::from_phi_analysis(0.0, vec![], vec![]);
        let result = CollapseDetector::evaluate(&ob, 0.95, 2.0);
        assert_eq!(result.verdict, CollapseVerdict::Collapsed);
        assert!(result.is_terminal);
    }

    #[test]
    fn test_open_state() {
        let ob = ObstructionBridge::from_phi_analysis(0.5, vec![0.3], vec![]);
        let result = CollapseDetector::evaluate(&ob, 0.8, 3.5);
        assert_eq!(result.verdict, CollapseVerdict::Open);
        assert!(!result.is_terminal);
    }

    #[test]
    fn test_invalid_density() {
        let ob = ObstructionBridge::from_phi_analysis(0.0, vec![], vec![]);
        let result = CollapseDetector::evaluate(&ob, -0.1, 2.0);
        assert_eq!(result.verdict, CollapseVerdict::Invalid);
    }
}
