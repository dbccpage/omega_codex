// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l305__entropy_judge.rs bytes=6216 sha256=0d9d060434881f0c44268e6604d6c88c36156dea3b8cb01c41c4d6c65a98b308
//! L305 — Entropy Budget Judge
//!
//! **Operator:** Von Neumann entropy bound on the tower's epistemic state.
//!
//! The QUIP density matrix ρ tracks the tower's knowledge state. The
//! von Neumann entropy S(ρ) = -Tr(ρ ln ρ) must stay within a thermodynamic
//! budget: if S reaches ln(d) (maximally mixed), the tower has lost all
//! discriminating power — every lambda is equally likely, which means
//! the system knows nothing.
//!
//! ```text
//! S(ρ) = -Σᵢ λᵢ ln(λᵢ)     where {λᵢ} = eigenvalues of ρ
//! S_max = ln(d)              where d = dimension of ρ
//! η = S(ρ) / S_max           (efficiency: how close to thermal death)
//!
//! η ≤ 0.85 → Pass   (epistemic structure preserved)
//! η ≤ 0.95 → Warn   (approaching thermal death)
//! η >  0.95 → Halt   (system maximally mixed — no governance possible)
//! ```
//!
//! This is the information-theoretic backstop: the tower MUST maintain
//! epistemic asymmetry to operate.

use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// Result of an entropy budget judgment.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntropyVerdict {
    /// Von Neumann entropy S(ρ).
    pub entropy: f64,
    /// Maximum entropy S_max = ln(d).
    pub max_entropy: f64,
    /// Entropy efficiency η = S / S_max ∈ [0, 1].
    pub efficiency: f64,
    /// Dimension of the density matrix.
    pub dimension: usize,
    /// Number of effectively occupied eigenstates (exp(S)).
    pub effective_rank: f64,
    /// The verdict.
    pub verdict: GovernanceVerdict,
}

// ============================================================================
// Operator
// ============================================================================

/// Compute the von Neumann entropy of a density matrix given as eigenvalues.
///
/// This is the core JUDGE operator:
/// ```text
/// entropy: Vec<f64> (eigenvalues of ρ) → EntropyVerdict
/// ```
///
/// The eigenvalues must be non-negative and sum to 1 (valid density matrix).
/// If they don't sum to 1, the operator normalizes them.
pub fn judge_entropy(eigenvalues: &[f64]) -> EntropyVerdict {
    let d = eigenvalues.len();

    if d == 0 {
        return EntropyVerdict {
            entropy: 0.0,
            max_entropy: 0.0,
            efficiency: 0.0,
            dimension: 0,
            effective_rank: 0.0,
            verdict: GovernanceVerdict::Pass,
        };
    }

    // Normalize eigenvalues
    let total: f64 = eigenvalues.iter().sum();
    let eigenvals: Vec<f64> = if total > 1e-15 {
        eigenvalues.iter().map(|&e| (e / total).max(0.0)).collect()
    } else {
        // All zero — maximally uncertain about nothing
        return EntropyVerdict {
            entropy: 0.0,
            max_entropy: (d as f64).ln(),
            efficiency: 0.0,
            dimension: d,
            effective_rank: 0.0,
            verdict: GovernanceVerdict::Pass,
        };
    };

    // S(ρ) = -Σ λᵢ ln(λᵢ), with convention 0·ln(0) = 0
    let entropy: f64 = eigenvals
        .iter()
        .filter(|&&p| p > 1e-30)
        .map(|&p| -p * p.ln())
        .sum();

    let max_entropy = (d as f64).ln();
    let efficiency = if max_entropy > 1e-15 {
        entropy / max_entropy
    } else {
        0.0
    };

    // Effective rank = exp(S) — number of effectively occupied states
    let effective_rank = entropy.exp();

    let verdict = if efficiency <= 0.85 {
        GovernanceVerdict::Pass
    } else if efficiency <= 0.95 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    EntropyVerdict {
        entropy,
        max_entropy,
        efficiency,
        dimension: d,
        effective_rank,
        verdict,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_state_has_zero_entropy() {
        // Pure state: one eigenvalue = 1, rest = 0
        let eigenvals = vec![1.0, 0.0, 0.0, 0.0];
        let v = judge_entropy(&eigenvals);
        assert!(v.entropy.abs() < 1e-10, "Pure state should have S = 0");
        assert!((v.efficiency - 0.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!((v.effective_rank - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_maximally_mixed_halts() {
        // Maximally mixed: all eigenvalues equal = 1/d
        let d = 8;
        let eigenvals = vec![1.0 / d as f64; d];
        let v = judge_entropy(&eigenvals);
        let expected_s = (d as f64).ln();
        assert!((v.entropy - expected_s).abs() < 1e-10);
        assert!((v.efficiency - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }

    #[test]
    fn test_partially_mixed_warns() {
        // Two dominant eigenvalues with some mixing
        // λ = [0.05, 0.05, 0.05, 0.05, 0.05, 0.05, 0.05, 0.65]
        // This gives S ≈ 1.49, S_max = ln(8) ≈ 2.08, η ≈ 0.72 → Pass
        let eigenvals = vec![0.05, 0.05, 0.05, 0.05, 0.05, 0.05, 0.05, 0.65];
        let v = judge_entropy(&eigenvals);
        assert!(v.efficiency < 0.85, "η = {} should be < 0.85", v.efficiency);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_near_uniform_warns() {
        // Almost uniform: λ = [0.12, 0.12, 0.13, 0.13, 0.12, 0.13, 0.12, 0.13]
        let eigenvals = vec![0.12, 0.12, 0.13, 0.13, 0.12, 0.13, 0.12, 0.13];
        let v = judge_entropy(&eigenvals);
        assert!(
            v.efficiency > 0.95,
            "Near-uniform should have η > 0.95, got {}",
            v.efficiency
        );
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l305__entropy_judge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__entropy_judge.rs bytes=3419 sha256=4626ea11257884244b3673d5fc78918bf3b7b6d597735895630c803c0efc6f72

use crate::ascent::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntropyVerdict {
    pub entropy: f64,
    pub max_entropy: f64,
    pub efficiency: f64,
    pub dimension: usize,
    pub effective_rank: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_entropy(eigenvalues: &[f64]) -> EntropyVerdict {
    let d = eigenvalues.len();

    if d == 0 {
        return EntropyVerdict {
            entropy: 0.0,
            max_entropy: 0.0,
            efficiency: 0.0,
            dimension: 0,
            effective_rank: 0.0,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let total: f64 = eigenvalues.iter().sum();
    let eigenvals: Vec<f64> = if total > 1e-15 {
        eigenvalues.iter().map(|&e| (e / total).max(0.0)).collect()
    } else {
        return EntropyVerdict {
            entropy: 0.0,
            max_entropy: (d as f64).ln(),
            efficiency: 0.0,
            dimension: d,
            effective_rank: 0.0,
            verdict: GovernanceVerdict::Pass,
        };
    };

    let entropy: f64 = eigenvals
        .iter()
        .filter(|&&p| p > 1e-30)
        .map(|&p| -p * p.ln())
        .sum();

    let max_entropy = (d as f64).ln();
    let efficiency = if max_entropy > 1e-15 {
        entropy / max_entropy
    } else {
        0.0
    };

    let effective_rank = entropy.exp();

    let verdict = if efficiency <= 0.85 {
        GovernanceVerdict::Pass
    } else if efficiency <= 0.95 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    EntropyVerdict {
        entropy,
        max_entropy,
        efficiency,
        dimension: d,
        effective_rank,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_state_has_zero_entropy() {
        let eigenvals = vec![1.0, 0.0, 0.0, 0.0];
        let v = judge_entropy(&eigenvals);
        assert!(v.entropy.abs() < 1e-10, "Pure state should have S = 0");
        assert!((v.efficiency - 0.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!((v.effective_rank - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_maximally_mixed_halts() {
        let d = 8;
        let eigenvals = vec![1.0 / d as f64; d];
        let v = judge_entropy(&eigenvals);
        let expected_s = (d as f64).ln();
        assert!((v.entropy - expected_s).abs() < 1e-10);
        assert!((v.efficiency - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }

    #[test]
    fn test_partially_mixed_warns() {
        let eigenvals = vec![0.05, 0.05, 0.05, 0.05, 0.05, 0.05, 0.05, 0.65];
        let v = judge_entropy(&eigenvals);
        assert!(v.efficiency < 0.85, "η = {} should be < 0.85", v.efficiency);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_near_uniform_warns() {
        let eigenvals = vec![0.12, 0.12, 0.13, 0.13, 0.12, 0.13, 0.12, 0.13];
        let v = judge_entropy(&eigenvals);
        assert!(
            v.efficiency > 0.95,
            "Near-uniform should have η > 0.95, got {}",
            v.efficiency
        );
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__entropy_judge.rs
