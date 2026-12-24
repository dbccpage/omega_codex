
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CitrinitasProfile {
    pub goals_served: usize,
    pub total_goals: usize,
    pub primary_contribution: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CitrinitasVerdict {
    pub purpose_clarity: f64,
    pub coverage: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_citrinitas(profile: &CitrinitasProfile) -> CitrinitasVerdict {
    let coverage = if profile.total_goals > 0 {
        profile.goals_served as f64 / profile.total_goals as f64
    } else {
        0.0
    };

    let clarity = profile.primary_contribution * (1.0 - coverage * 0.5);

    let verdict = if clarity >= 0.7 {
        GovernanceVerdict::Pass
    } else if clarity >= 0.4 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CitrinitasVerdict {
        purpose_clarity: clarity,
        coverage,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clear_purpose() {
        let p = CitrinitasProfile {
            goals_served: 1,
            total_goals: 10,
            primary_contribution: 0.95,
        };
        let v = judge_citrinitas(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }
}
