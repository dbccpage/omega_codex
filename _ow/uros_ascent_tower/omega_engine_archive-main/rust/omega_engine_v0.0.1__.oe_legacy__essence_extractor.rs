
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct EssenceProfile {
    pub total_mi: f64,
    pub residual_mi: f64,
    pub original_dim: usize,
    pub summary_dim: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EssenceVerdict {
    pub sufficiency: f64,
    pub compression_ratio: f64,
    pub efficiency: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_essence(profile: &EssenceProfile) -> EssenceVerdict {
    let sufficiency = if profile.total_mi > 1e-15 {
        1.0 - (profile.residual_mi / profile.total_mi).clamp(0.0, 1.0)
    } else {
        1.0 // No information to lose
    };

    let compression_ratio = if profile.original_dim > 0 {
        profile.summary_dim as f64 / profile.original_dim as f64
    } else {
        1.0
    };

    let efficiency = if compression_ratio > 1e-15 {
        sufficiency / compression_ratio
    } else {
        f64::INFINITY
    };

    let verdict = if sufficiency >= 0.95 {
        GovernanceVerdict::Pass
    } else if sufficiency >= 0.80 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    EssenceVerdict {
        sufficiency,
        compression_ratio,
        efficiency,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_sufficiency() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 0.0,
            original_dim: 100,
            summary_dim: 5,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_lossy_summarization_warns() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 1.5,
            original_dim: 100,
            summary_dim: 10,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 0.85).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }

    #[test]
    fn test_critical_loss_halts() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 5.0,
            original_dim: 50,
            summary_dim: 5,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 0.50).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
