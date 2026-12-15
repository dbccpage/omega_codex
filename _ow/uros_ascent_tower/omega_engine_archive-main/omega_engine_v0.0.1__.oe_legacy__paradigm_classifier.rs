
use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ParadigmState {
    NormalScience,
    AnomalyAccumulation,
    Crisis,
    Revolution,
    NewNormal,
}

#[derive(Debug, Clone)]
pub struct ParadigmProfile {
    pub anomaly_count: usize,
    pub total_phenomena: usize,
    pub proposes_new_axioms: bool,
    pub backward_compatible: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParadigmVerdict {
    pub state: ParadigmState,
    pub anomaly_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_paradigm(profile: &ParadigmProfile) -> ParadigmVerdict {
    let ratio = if profile.total_phenomena > 0 {
        profile.anomaly_count as f64 / profile.total_phenomena as f64
    } else {
        0.0
    };

    let state = if !profile.proposes_new_axioms && ratio < 0.1 {
        ParadigmState::NormalScience
    } else if !profile.proposes_new_axioms && ratio < 0.3 {
        ParadigmState::AnomalyAccumulation
    } else if !profile.proposes_new_axioms {
        ParadigmState::Crisis
    } else if profile.backward_compatible {
        ParadigmState::NewNormal
    } else {
        ParadigmState::Revolution
    };

    let verdict = match state {
        ParadigmState::NormalScience | ParadigmState::NewNormal => GovernanceVerdict::Pass,
        ParadigmState::AnomalyAccumulation => GovernanceVerdict::Warn,
        ParadigmState::Crisis | ParadigmState::Revolution => GovernanceVerdict::Halt,
    };

    ParadigmVerdict {
        state,
        anomaly_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_normal_science() {
        let p = ParadigmProfile {
            anomaly_count: 1,
            total_phenomena: 100,
            proposes_new_axioms: false,
            backward_compatible: true,
        };
        assert_eq!(judge_paradigm(&p).state, ParadigmState::NormalScience);
    }

    #[test]
    fn test_revolution() {
        let p = ParadigmProfile {
            anomaly_count: 50,
            total_phenomena: 100,
            proposes_new_axioms: true,
            backward_compatible: false,
        };
        assert_eq!(judge_paradigm(&p).state, ParadigmState::Revolution);
    }
}
