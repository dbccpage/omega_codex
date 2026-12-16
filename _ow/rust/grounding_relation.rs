// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l384__grounding_relation.rs bytes=1933 sha256=0c68ac0f525ca9b9b718b03ccd0709a4f60db596fc4d0ce2b1a0985809458c2b
//! L384 — Grounding Relation Judge
//!
//! **Operator:** Validates metaphysical grounding — does A fully ground B?
//!
//! B is grounded in A if: (1) A necessitates B, (2) A explains B,
//! (3) B is not more fundamental than A (well-foundedness).

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct GroundingProfile {
    /// Does A necessitate B? (A → necessarily B)
    pub necessitation: f64,
    /// Does A explain B? (explanatory strength)
    pub explanation: f64,
    /// Is the grounding well-founded? (no circular grounding)
    pub well_founded: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GroundingVerdict {
    pub grounding_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_grounding(profile: &GroundingProfile) -> GroundingVerdict {
    let base = if profile.well_founded { 1.0 } else { 0.0 };
    let score = base * profile.necessitation.min(profile.explanation);

    let verdict = if score >= 0.9 {
        GovernanceVerdict::Pass
    } else if score >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    GroundingVerdict {
        grounding_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_well_grounded() {
        let p = GroundingProfile {
            necessitation: 0.95,
            explanation: 0.98,
            well_founded: true,
        };
        assert_eq!(judge_grounding(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_circular_grounding() {
        let p = GroundingProfile {
            necessitation: 1.0,
            explanation: 1.0,
            well_founded: false,
        };
        assert_eq!(judge_grounding(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l384__grounding_relation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__grounding_relation.rs bytes=1508 sha256=8f07014f33d676b96cc8ffacd19fe6f70cf2c0c633b96824a93d1fedaa7ec3a7

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct GroundingProfile {
    pub necessitation: f64,
    pub explanation: f64,
    pub well_founded: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GroundingVerdict {
    pub grounding_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_grounding(profile: &GroundingProfile) -> GroundingVerdict {
    let base = if profile.well_founded { 1.0 } else { 0.0 };
    let score = base * profile.necessitation.min(profile.explanation);

    let verdict = if score >= 0.9 {
        GovernanceVerdict::Pass
    } else if score >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    GroundingVerdict {
        grounding_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_well_grounded() {
        let p = GroundingProfile {
            necessitation: 0.95,
            explanation: 0.98,
            well_founded: true,
        };
        assert_eq!(judge_grounding(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_circular_grounding() {
        let p = GroundingProfile {
            necessitation: 1.0,
            explanation: 1.0,
            well_founded: false,
        };
        assert_eq!(judge_grounding(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__grounding_relation.rs
