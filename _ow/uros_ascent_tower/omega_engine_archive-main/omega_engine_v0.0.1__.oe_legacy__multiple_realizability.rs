
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct RealizabilityProfile {
    pub implementation_count: usize,
    pub all_pass_tests: bool,
    pub max_divergence: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RealizabilityVerdict {
    pub is_multiply_realizable: bool,
    pub implementation_count: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_realizability(profile: &RealizabilityProfile) -> RealizabilityVerdict {
    let is_mr = profile.implementation_count > 1 && profile.all_pass_tests;

    let verdict = if is_mr && profile.max_divergence < 0.01 {
        GovernanceVerdict::Pass
    } else if profile.implementation_count > 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // Unique implementation — fragile
    };

    RealizabilityVerdict {
        is_multiply_realizable: is_mr,
        implementation_count: profile.implementation_count,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_multiply_realizable() {
        let p = RealizabilityProfile {
            implementation_count: 3,
            all_pass_tests: true,
            max_divergence: 0.0,
        };
        assert_eq!(judge_realizability(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_single_implementation() {
        let p = RealizabilityProfile {
            implementation_count: 1,
            all_pass_tests: true,
            max_divergence: 0.0,
        };
        assert_eq!(judge_realizability(&p).verdict, GovernanceVerdict::Halt);
    }
}
