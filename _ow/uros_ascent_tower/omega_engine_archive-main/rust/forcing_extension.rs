// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l380__forcing_extension.rs bytes=2000 sha256=aa145067d9ea8b332ec3e169dfc6d95330c17b4bc4e55159b15d7b69c9dc6a77
//! L380 — Forcing Extension Judge
//!
//! **Operator:** Tests if a lambda's properties survive generic extensions.
//!
//! Cohen forcing builds new models V[G] ⊇ V. Properties that are "absolute"
//! (Σ₁ formulas) survive. Non-absolute properties may change. This judge
//! tests absoluteness.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ForcingProfile {
    /// Total properties of the lambda.
    pub total_properties: usize,
    /// Number of absolute (Δ₁) properties — immune to forcing.
    pub absolute_properties: usize,
    /// Number of properties that could change in V[G].
    pub forceable_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ForcingVerdict {
    pub absoluteness_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_forcing(profile: &ForcingProfile) -> ForcingVerdict {
    let total = profile.total_properties.max(1);
    let ratio = profile.absolute_properties as f64 / total as f64;

    let verdict = if ratio >= 0.9 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ForcingVerdict {
        absoluteness_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_absolute() {
        let p = ForcingProfile {
            total_properties: 10,
            absolute_properties: 10,
            forceable_properties: 0,
        };
        assert_eq!(judge_forcing(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mostly_forceable() {
        let p = ForcingProfile {
            total_properties: 10,
            absolute_properties: 2,
            forceable_properties: 8,
        };
        assert_eq!(judge_forcing(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l380__forcing_extension.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__forcing_extension.rs bytes=1523 sha256=83dd3b383fccea4f9380c0c79e7b7022f1ee8ad1bb2af2d70979382cac88e14f

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ForcingProfile {
    pub total_properties: usize,
    pub absolute_properties: usize,
    pub forceable_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ForcingVerdict {
    pub absoluteness_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_forcing(profile: &ForcingProfile) -> ForcingVerdict {
    let total = profile.total_properties.max(1);
    let ratio = profile.absolute_properties as f64 / total as f64;

    let verdict = if ratio >= 0.9 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ForcingVerdict {
        absoluteness_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_absolute() {
        let p = ForcingProfile {
            total_properties: 10,
            absolute_properties: 10,
            forceable_properties: 0,
        };
        assert_eq!(judge_forcing(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mostly_forceable() {
        let p = ForcingProfile {
            total_properties: 10,
            absolute_properties: 2,
            forceable_properties: 8,
        };
        assert_eq!(judge_forcing(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__forcing_extension.rs
