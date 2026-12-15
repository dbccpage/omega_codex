// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l407__unity_of_science.rs bytes=1749 sha256=c32456e85452e70c153aacb7f2edac7d019291b0979f7f6c27d58152a86b0d86
//! L407 — Unity of Science Judge
//!
//! **Operator:** Tests if inter-field reduction preserves explanatory power.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct UnityProfile {
    /// Explanations in the higher-level field.
    pub higher_explanations: usize,
    /// Explanations preserved after reduction.
    pub preserved_after_reduction: usize,
    /// New explanations gained from reduction.
    pub new_explanations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnityVerdict {
    pub preservation_ratio: f64,
    pub net_gain: i64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_unity(profile: &UnityProfile) -> UnityVerdict {
    let total = profile.higher_explanations.max(1);
    let preservation = profile.preserved_after_reduction as f64 / total as f64;
    let net_gain = profile.new_explanations as i64
        - (profile.higher_explanations as i64 - profile.preserved_after_reduction as i64);

    let verdict = if preservation >= 0.9 && net_gain >= 0 {
        GovernanceVerdict::Pass
    } else if preservation >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    UnityVerdict {
        preservation_ratio: preservation,
        net_gain,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_successful_reduction() {
        let p = UnityProfile {
            higher_explanations: 20,
            preserved_after_reduction: 19,
            new_explanations: 5,
        };
        assert_eq!(judge_unity(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l407__unity_of_science.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__unity_of_science.rs bytes=1481 sha256=8b8a32d9adb2f39d7447e89d6a93e6fee0da4e86f45f152510fe194c723b4558

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct UnityProfile {
    pub higher_explanations: usize,
    pub preserved_after_reduction: usize,
    pub new_explanations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnityVerdict {
    pub preservation_ratio: f64,
    pub net_gain: i64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_unity(profile: &UnityProfile) -> UnityVerdict {
    let total = profile.higher_explanations.max(1);
    let preservation = profile.preserved_after_reduction as f64 / total as f64;
    let net_gain = profile.new_explanations as i64
        - (profile.higher_explanations as i64 - profile.preserved_after_reduction as i64);

    let verdict = if preservation >= 0.9 && net_gain >= 0 {
        GovernanceVerdict::Pass
    } else if preservation >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    UnityVerdict {
        preservation_ratio: preservation,
        net_gain,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_successful_reduction() {
        let p = UnityProfile {
            higher_explanations: 20,
            preserved_after_reduction: 19,
            new_explanations: 5,
        };
        assert_eq!(judge_unity(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__unity_of_science.rs
