
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct OuroborosProfile {
    pub cycle_detected: bool,
    pub convergent: bool,
    pub period: usize,
    pub energy_per_cycle: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OuroborosVerdict {
    pub is_productive: bool,
    pub cycle_type: String,
    pub verdict: GovernanceVerdict,
}

pub fn judge_ouroboros(profile: &OuroborosProfile) -> OuroborosVerdict {
    let (is_productive, cycle_type) = if !profile.cycle_detected {
        (true, "acyclic".to_string())
    } else if profile.convergent {
        (
            true,
            format!("convergent_spiral(period={})", profile.period),
        )
    } else {
        (false, format!("infinite_loop(period={})", profile.period))
    };

    let verdict =
        if !profile.cycle_detected || (profile.convergent && profile.energy_per_cycle < 0.1) {
            GovernanceVerdict::Pass
        } else if profile.convergent {
            GovernanceVerdict::Warn
        } else {
            GovernanceVerdict::Halt
        };

    OuroborosVerdict {
        is_productive,
        cycle_type,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_convergent_spiral() {
        let p = OuroborosProfile {
            cycle_detected: true,
            convergent: true,
            period: 3,
            energy_per_cycle: 0.01,
        };
        let v = judge_ouroboros(&p);
        assert!(v.is_productive);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_infinite_loop() {
        let p = OuroborosProfile {
            cycle_detected: true,
            convergent: false,
            period: 2,
            energy_per_cycle: 1.0,
        };
        assert_eq!(judge_ouroboros(&p).verdict, GovernanceVerdict::Halt);
    }
}
