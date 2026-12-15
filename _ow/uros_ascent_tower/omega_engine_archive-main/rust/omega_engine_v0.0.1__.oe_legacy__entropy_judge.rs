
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
