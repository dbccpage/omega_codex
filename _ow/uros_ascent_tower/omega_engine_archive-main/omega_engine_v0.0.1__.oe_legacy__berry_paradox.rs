
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct BerryProfile {
    pub spec_length: usize,
    pub object_complexity: usize,
    pub self_referential_bound: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BerryVerdict {
    pub complexity_ratio: f64,
    pub paradox_detected: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_berry(profile: &BerryProfile) -> BerryVerdict {
    let ratio = if profile.spec_length > 0 {
        profile.object_complexity as f64 / profile.spec_length as f64
    } else {
        f64::INFINITY
    };

    let paradox = profile.self_referential_bound && ratio > 1.0;

    let verdict = if !profile.self_referential_bound && ratio <= 2.0 {
        GovernanceVerdict::Pass
    } else if !paradox {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    BerryVerdict {
        complexity_ratio: ratio,
        paradox_detected: paradox,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_no_paradox() {
        let p = BerryProfile {
            spec_length: 100,
            object_complexity: 50,
            self_referential_bound: false,
        };
        assert_eq!(judge_berry(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_berry_paradox() {
        let p = BerryProfile {
            spec_length: 10,
            object_complexity: 100,
            self_referential_bound: true,
        };
        let v = judge_berry(&p);
        assert!(v.paradox_detected);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
