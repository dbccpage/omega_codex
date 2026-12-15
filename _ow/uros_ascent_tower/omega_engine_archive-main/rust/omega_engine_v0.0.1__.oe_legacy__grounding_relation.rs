
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct GroundingProfile {
    pub necessitation: f64,
    pub explanation: f64,
    pub well_founded: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GroundingVerdict {
    pub grounding_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_grounding(profile: &GroundingProfile) -> GroundingVerdict {
    let base = if profile.well_founded { 1.0 } else { 0.0 };
    let score = base * profile.necessitation.min(profile.explanation);

    let verdict = if score >= 0.9 {
        GovernanceVerdict::Pass
    } else if score >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    GroundingVerdict {
        grounding_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_well_grounded() {
        let p = GroundingProfile {
            necessitation: 0.95,
            explanation: 0.98,
            well_founded: true,
        };
        assert_eq!(judge_grounding(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_circular_grounding() {
        let p = GroundingProfile {
            necessitation: 1.0,
            explanation: 1.0,
            well_founded: false,
        };
        assert_eq!(judge_grounding(&p).verdict, GovernanceVerdict::Halt);
    }
}
