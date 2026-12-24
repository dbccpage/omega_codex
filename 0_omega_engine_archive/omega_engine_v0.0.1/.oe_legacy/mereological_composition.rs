
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct MereologyProfile {
    pub part_count: usize,
    pub closure: bool,
    pub bonded: bool,
    pub functional_unity: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MereologyVerdict {
    pub is_genuine_whole: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_mereology(profile: &MereologyProfile) -> MereologyVerdict {
    let genuine = profile.closure && profile.bonded && profile.functional_unity >= 0.8;

    let verdict = if genuine {
        GovernanceVerdict::Pass
    } else if profile.closure || profile.bonded {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    MereologyVerdict {
        is_genuine_whole: genuine,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_genuine_whole() {
        let p = MereologyProfile {
            part_count: 5,
            closure: true,
            bonded: true,
            functional_unity: 0.95,
        };
        assert_eq!(judge_mereology(&p).verdict, GovernanceVerdict::Pass);
    }
}
