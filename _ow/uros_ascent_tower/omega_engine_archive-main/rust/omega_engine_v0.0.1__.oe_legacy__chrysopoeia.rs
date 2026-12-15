
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TransmutationProfile {
    pub homotopy_distance: f64,
    pub deformation_steps: usize,
    pub max_distortion: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransmutationVerdict {
    pub is_transmutable: bool,
    pub distance: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_transmutation(profile: &TransmutationProfile) -> TransmutationVerdict {
    let transmutable = profile.homotopy_distance < 0.1;

    let verdict = if transmutable && profile.max_distortion < 0.1 {
        GovernanceVerdict::Pass
    } else if profile.homotopy_distance < 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    TransmutationVerdict {
        is_transmutable: transmutable,
        distance: profile.homotopy_distance,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_homotopic() {
        let p = TransmutationProfile {
            homotopy_distance: 0.0,
            deformation_steps: 10,
            max_distortion: 0.01,
        };
        assert_eq!(judge_transmutation(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_non_homotopic() {
        let p = TransmutationProfile {
            homotopy_distance: 5.0,
            deformation_steps: 0,
            max_distortion: 5.0,
        };
        assert_eq!(judge_transmutation(&p).verdict, GovernanceVerdict::Halt);
    }
}
