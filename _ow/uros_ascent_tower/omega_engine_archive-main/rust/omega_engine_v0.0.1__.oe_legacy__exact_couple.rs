
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ExactCoupleProfile {
    pub defects: [f64; 3],
    pub convergence: f64,
    pub pages_to_stabilize: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExactCoupleVerdict {
    pub max_defect: f64,
    pub convergence: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_exact_couple(profile: &ExactCoupleProfile) -> ExactCoupleVerdict {
    let max_defect = profile.defects.iter().cloned().fold(0.0f64, f64::max);
    let _score = (1.0 - max_defect).min(profile.convergence);

    let verdict = if max_defect < 1e-10 && profile.convergence >= 0.95 {
        GovernanceVerdict::Pass
    } else if max_defect < 0.1 && profile.convergence >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ExactCoupleVerdict {
        max_defect,
        convergence: profile.convergence,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_couple() {
        let p = ExactCoupleProfile {
            defects: [0.0, 0.0, 0.0],
            convergence: 1.0,
            pages_to_stabilize: 3,
        };
        assert_eq!(judge_exact_couple(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_non_exact() {
        let p = ExactCoupleProfile {
            defects: [0.5, 0.0, 0.0],
            convergence: 0.9,
            pages_to_stabilize: 10,
        };
        assert_eq!(judge_exact_couple(&p).verdict, GovernanceVerdict::Halt);
    }
}
