//! L388 — Modal Stability Judge
//!
//! **Operator:** Tests if properties hold across all accessible possible worlds.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ModalProfile {
    /// Total possible worlds examined.
    pub worlds_examined: usize,
    /// Worlds where the property holds.
    pub worlds_satisfied: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModalVerdict {
    pub necessity_ratio: f64,
    pub is_necessary: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_modal_stability(profile: &ModalProfile) -> ModalVerdict {
    let ratio = if profile.worlds_examined > 0 {
        profile.worlds_satisfied as f64 / profile.worlds_examined as f64
    } else {
        1.0
    };
    let necessary = (ratio - 1.0).abs() < 1e-10;

    let verdict = if necessary {
        GovernanceVerdict::Pass
    } else if ratio >= 0.9 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ModalVerdict {
        necessity_ratio: ratio,
        is_necessary: necessary,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_necessary_property() {
        let p = ModalProfile {
            worlds_examined: 100,
            worlds_satisfied: 100,
        };
        assert_eq!(judge_modal_stability(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_contingent() {
        let p = ModalProfile {
            worlds_examined: 100,
            worlds_satisfied: 60,
        };
        assert_eq!(judge_modal_stability(&p).verdict, GovernanceVerdict::Halt);
    }
}
