// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l404__interdisciplinary_bridge.rs bytes=1462 sha256=ec8a3346c14eda0a695c0f1747a1f317aa39b3bf581353d78b91ae067b9de202
//! L404 — Interdisciplinary Bridge Judge
//!
//! **Operator:** Tests if a lambda legitimately connects two mathematical fields.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct BridgeProfile {
    /// Does the bridge preserve structure from field A?
    pub preserves_a: f64,
    /// Does the bridge preserve structure from field B?
    pub preserves_b: f64,
    /// Is the bridge functorial? (commutes with morphisms)
    pub functorial: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BridgeVerdict {
    pub bridge_quality: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_bridge(profile: &BridgeProfile) -> BridgeVerdict {
    let quality = profile.preserves_a.min(profile.preserves_b) * profile.functorial;

    let verdict = if quality >= 0.8 {
        GovernanceVerdict::Pass
    } else if quality >= 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    BridgeVerdict {
        bridge_quality: quality,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strong_bridge() {
        let p = BridgeProfile {
            preserves_a: 0.95,
            preserves_b: 0.9,
            functorial: 0.95,
        };
        assert_eq!(judge_bridge(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l404__interdisciplinary_bridge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__interdisciplinary_bridge.rs bytes=1151 sha256=84f35fa6cb9fbcd428c1c509462d1181d599031a0427256c79fa894106023e1f

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct BridgeProfile {
    pub preserves_a: f64,
    pub preserves_b: f64,
    pub functorial: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BridgeVerdict {
    pub bridge_quality: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_bridge(profile: &BridgeProfile) -> BridgeVerdict {
    let quality = profile.preserves_a.min(profile.preserves_b) * profile.functorial;

    let verdict = if quality >= 0.8 {
        GovernanceVerdict::Pass
    } else if quality >= 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    BridgeVerdict {
        bridge_quality: quality,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strong_bridge() {
        let p = BridgeProfile {
            preserves_a: 0.95,
            preserves_b: 0.9,
            functorial: 0.95,
        };
        assert_eq!(judge_bridge(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__interdisciplinary_bridge.rs
