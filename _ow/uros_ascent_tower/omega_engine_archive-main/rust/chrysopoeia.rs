// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l395__chrysopoeia.rs bytes=2085 sha256=6986a04be44995eab3804b0ce00e215c0a797ce92edd7bf521aa89148e59a6d9
//! L395 — Chrysopoeia (Transmutation) Judge
//!
//! **Operator:** Tests if lambda A can be continuously deformed to lambda B.
//!
//! In homotopy theory: do A and B belong to the same connected component
//! of the operator space? Is there a path γ: [0,1] → Op such that γ(0) = A, γ(1) = B?

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TransmutationProfile {
    /// Homotopy distance between A and B (0 = homotopic).
    pub homotopy_distance: f64,
    /// Number of intermediate steps in the deformation.
    pub deformation_steps: usize,
    /// Maximum distortion at any step.
    pub max_distortion: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransmutationVerdict {
    pub is_transmutable: bool,
    pub distance: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_transmutation(profile: &TransmutationProfile) -> TransmutationVerdict {
    let transmutable = profile.homotopy_distance < 0.1;

    let verdict = if transmutable && profile.max_distortion < 0.1 {
        GovernanceVerdict::Pass
    } else if profile.homotopy_distance < 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    TransmutationVerdict {
        is_transmutable: transmutable,
        distance: profile.homotopy_distance,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_homotopic() {
        let p = TransmutationProfile {
            homotopy_distance: 0.0,
            deformation_steps: 10,
            max_distortion: 0.01,
        };
        assert_eq!(judge_transmutation(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_non_homotopic() {
        let p = TransmutationProfile {
            homotopy_distance: 5.0,
            deformation_steps: 0,
            max_distortion: 5.0,
        };
        assert_eq!(judge_transmutation(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l395__chrysopoeia.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__chrysopoeia.rs bytes=1621 sha256=4fe49bb80acf6261e5c2867228642c973ff8b0918f3f42b3276e045784fefa49

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TransmutationProfile {
    pub homotopy_distance: f64,
    pub deformation_steps: usize,
    pub max_distortion: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransmutationVerdict {
    pub is_transmutable: bool,
    pub distance: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_transmutation(profile: &TransmutationProfile) -> TransmutationVerdict {
    let transmutable = profile.homotopy_distance < 0.1;

    let verdict = if transmutable && profile.max_distortion < 0.1 {
        GovernanceVerdict::Pass
    } else if profile.homotopy_distance < 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    TransmutationVerdict {
        is_transmutable: transmutable,
        distance: profile.homotopy_distance,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_homotopic() {
        let p = TransmutationProfile {
            homotopy_distance: 0.0,
            deformation_steps: 10,
            max_distortion: 0.01,
        };
        assert_eq!(judge_transmutation(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_non_homotopic() {
        let p = TransmutationProfile {
            homotopy_distance: 5.0,
            deformation_steps: 0,
            max_distortion: 5.0,
        };
        assert_eq!(judge_transmutation(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__chrysopoeia.rs
