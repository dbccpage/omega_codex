
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct DerivedProfile {
    pub tilting_existence: f64,
    pub endomorphism_match: f64,
    pub amplitude: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerivedVerdict {
    pub derived_score: f64,
    pub amplitude: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_derived_equivalence(profile: &DerivedProfile) -> DerivedVerdict {
    let score = profile.tilting_existence * profile.endomorphism_match;
    let verdict = if score >= 0.9 {
        GovernanceVerdict::Pass
    } else if score >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    DerivedVerdict {
        derived_score: score,
        amplitude: profile.amplitude,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rickard_equivalence() {
        let p = DerivedProfile {
            tilting_existence: 1.0,
            endomorphism_match: 0.95,
            amplitude: 3,
        };
        assert_eq!(
            judge_derived_equivalence(&p).verdict,
            GovernanceVerdict::Pass
        );
    }
}
