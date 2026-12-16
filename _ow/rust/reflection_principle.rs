// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l378__reflection_principle.rs bytes=1898 sha256=35b0917d07386b2bf47e352fd6f9be98faa5968541ac628697fc118bb72fcbbd
//! L378 — Reflection Principle Judge
//!
//! **Operator:** Tests if a lambda can faithfully model a fragment of itself.
//!
//! The reflection principle states that if T ⊢ φ then T ⊢ φ holds in a
//! submodel. This judge measures how faithfully a lambda's
//! self-model captures its actual behavior.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ReflectionProfile {
    /// Properties of the actual lambda.
    pub actual_properties: usize,
    /// Properties correctly reflected in the self-model.
    pub reflected_properties: usize,
    /// Properties incorrectly reflected (distortions).
    pub distorted_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReflectionVerdict {
    pub fidelity: f64,
    pub distortion_rate: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_reflection(profile: &ReflectionProfile) -> ReflectionVerdict {
    let total = profile.actual_properties.max(1);
    let fidelity = profile.reflected_properties as f64 / total as f64;
    let distortion = profile.distorted_properties as f64 / total as f64;

    let verdict = if fidelity >= 0.95 && distortion <= 0.05 {
        GovernanceVerdict::Pass
    } else if fidelity >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ReflectionVerdict {
        fidelity,
        distortion_rate: distortion,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_faithful_reflection() {
        let p = ReflectionProfile {
            actual_properties: 20,
            reflected_properties: 20,
            distorted_properties: 0,
        };
        assert_eq!(judge_reflection(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l378__reflection_principle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__reflection_principle.rs bytes=1423 sha256=4c329a5c9e655a5bc305a3068cfcff0aa8e6e6d65e53523f10b9ff417ed06eaa

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ReflectionProfile {
    pub actual_properties: usize,
    pub reflected_properties: usize,
    pub distorted_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReflectionVerdict {
    pub fidelity: f64,
    pub distortion_rate: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_reflection(profile: &ReflectionProfile) -> ReflectionVerdict {
    let total = profile.actual_properties.max(1);
    let fidelity = profile.reflected_properties as f64 / total as f64;
    let distortion = profile.distorted_properties as f64 / total as f64;

    let verdict = if fidelity >= 0.95 && distortion <= 0.05 {
        GovernanceVerdict::Pass
    } else if fidelity >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ReflectionVerdict {
        fidelity,
        distortion_rate: distortion,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_faithful_reflection() {
        let p = ReflectionProfile {
            actual_properties: 20,
            reflected_properties: 20,
            distorted_properties: 0,
        };
        assert_eq!(judge_reflection(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__reflection_principle.rs
