
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct RGProfile {
    pub relevant_ops: usize,
    pub irrelevant_ops: usize,
    pub marginal_ops: usize,
    pub has_fixed_point: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RGVerdict {
    pub predictivity: f64,
    pub has_fixed_point: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_rg_flow(profile: &RGProfile) -> RGVerdict {
    let total = (profile.relevant_ops + profile.irrelevant_ops + profile.marginal_ops).max(1);
    let predictivity = (profile.irrelevant_ops + profile.marginal_ops) as f64 / total as f64;

    let verdict = if profile.has_fixed_point && predictivity >= 0.8 {
        GovernanceVerdict::Pass
    } else if profile.has_fixed_point {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    RGVerdict {
        predictivity,
        has_fixed_point: profile.has_fixed_point,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_good_rg() {
        let p = RGProfile {
            relevant_ops: 2,
            irrelevant_ops: 8,
            marginal_ops: 1,
            has_fixed_point: true,
        };
        assert_eq!(judge_rg_flow(&p).verdict, GovernanceVerdict::Pass);
    }
}
