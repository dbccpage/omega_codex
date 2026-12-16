// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l388__modal_stability.rs bytes=1763 sha256=899a75a2de0a2f3b88c6573d8f311e9071690c424d481c8c09738c57b9ab2298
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l388__modal_stability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__modal_stability.rs bytes=1556 sha256=937655d544e17ec509846598ef163f850505ef99f616586857ce1bbaba6f8b6f

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ModalProfile {
    pub worlds_examined: usize,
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
// --- end source: omega_engine_v0.0.1__.oe_legacy__modal_stability.rs
