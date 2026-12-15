
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct MoritaProfile {
    pub projectivity: f64,
    pub generation: f64,
    pub finiteness: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MoritaVerdict {
    pub morita_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_morita(profile: &MoritaProfile) -> MoritaVerdict {
    let score = profile
        .projectivity
        .min(profile.generation)
        .min(profile.finiteness);

    let verdict = if score >= 0.9 {
        GovernanceVerdict::Pass
    } else if score >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    MoritaVerdict {
        morita_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_morita() {
        let p = MoritaProfile {
            projectivity: 1.0,
            generation: 1.0,
            finiteness: 1.0,
        };
        assert_eq!(judge_morita(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_failed_generation() {
        let p = MoritaProfile {
            projectivity: 1.0,
            generation: 0.3,
            finiteness: 1.0,
        };
        assert_eq!(judge_morita(&p).verdict, GovernanceVerdict::Halt);
    }
}
