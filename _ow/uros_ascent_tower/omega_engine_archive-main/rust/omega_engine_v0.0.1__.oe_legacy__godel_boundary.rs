
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct GodelProfile {
    pub self_ref_depth: usize,
    pub references_own_consistency: bool,
    pub fixed_point_number: Option<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GodelVerdict {
    pub self_ref_depth: usize,
    pub boundary_crossed: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_godel_boundary(profile: &GodelProfile) -> GodelVerdict {
    let boundary_crossed = profile.references_own_consistency || profile.self_ref_depth > 2;

    let verdict = if profile.self_ref_depth == 0 && !profile.references_own_consistency {
        GovernanceVerdict::Pass
    } else if profile.self_ref_depth <= 2 && !profile.references_own_consistency {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    GodelVerdict {
        self_ref_depth: profile.self_ref_depth,
        boundary_crossed,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_no_self_reference() {
        let p = GodelProfile {
            self_ref_depth: 0,
            references_own_consistency: false,
            fixed_point_number: None,
        };
        assert_eq!(judge_godel_boundary(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_consistency_proof_halts() {
        let p = GodelProfile {
            self_ref_depth: 1,
            references_own_consistency: true,
            fixed_point_number: Some(42),
        };
        let v = judge_godel_boundary(&p);
        assert!(v.boundary_crossed);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
