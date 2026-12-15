
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct QuintessenceProfile {
    pub representations: usize,
    pub universal_invariants: usize,
    pub partial_invariants: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuintessenceVerdict {
    pub quintessence_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_quintessence(profile: &QuintessenceProfile) -> QuintessenceVerdict {
    let total = profile.universal_invariants + profile.partial_invariants;
    let ratio = if total > 0 {
        profile.universal_invariants as f64 / total as f64
    } else {
        0.0
    };

    let verdict = if ratio >= 0.7 && profile.universal_invariants >= 1 {
        GovernanceVerdict::Pass
    } else if profile.universal_invariants >= 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // No quintessence found
    };

    QuintessenceVerdict {
        quintessence_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strong_quintessence() {
        let p = QuintessenceProfile {
            representations: 5,
            universal_invariants: 3,
            partial_invariants: 1,
        };
        assert_eq!(judge_quintessence(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_no_quintessence() {
        let p = QuintessenceProfile {
            representations: 5,
            universal_invariants: 0,
            partial_invariants: 5,
        };
        assert_eq!(judge_quintessence(&p).verdict, GovernanceVerdict::Halt);
    }
}
