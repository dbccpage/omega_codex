// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l386__identity_criterion.rs bytes=1871 sha256=07d98de2ab909c4984951f0f9ae60cb31523f0583e0931d70839d84fc4e72a1e
//! L386 — Identity Criterion Judge (Leibniz's Law)
//!
//! **Operator:** Indiscernibility of identicals — if two objects share all
//! properties, they are identical.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct IdentityProfile {
    /// Total properties compared.
    pub total_properties: usize,
    /// Properties where the two objects agree.
    pub matching_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdentityVerdict {
    pub match_ratio: f64,
    pub are_identical: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_identity(profile: &IdentityProfile) -> IdentityVerdict {
    let ratio = if profile.total_properties > 0 {
        profile.matching_properties as f64 / profile.total_properties as f64
    } else {
        1.0
    };

    let identical = (ratio - 1.0).abs() < 1e-10;

    let verdict = if identical {
        GovernanceVerdict::Pass
    } else if ratio >= 0.9 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    IdentityVerdict {
        match_ratio: ratio,
        are_identical: identical,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identical() {
        let p = IdentityProfile {
            total_properties: 50,
            matching_properties: 50,
        };
        let v = judge_identity(&p);
        assert!(v.are_identical);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_distinct() {
        let p = IdentityProfile {
            total_properties: 50,
            matching_properties: 25,
        };
        assert_eq!(judge_identity(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l386__identity_criterion.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__identity_criterion.rs bytes=1610 sha256=3e6229320ea684ae78f738936710011336c41a660a4c865a9b6e440a28614754

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct IdentityProfile {
    pub total_properties: usize,
    pub matching_properties: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdentityVerdict {
    pub match_ratio: f64,
    pub are_identical: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_identity(profile: &IdentityProfile) -> IdentityVerdict {
    let ratio = if profile.total_properties > 0 {
        profile.matching_properties as f64 / profile.total_properties as f64
    } else {
        1.0
    };

    let identical = (ratio - 1.0).abs() < 1e-10;

    let verdict = if identical {
        GovernanceVerdict::Pass
    } else if ratio >= 0.9 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    IdentityVerdict {
        match_ratio: ratio,
        are_identical: identical,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identical() {
        let p = IdentityProfile {
            total_properties: 50,
            matching_properties: 50,
        };
        let v = judge_identity(&p);
        assert!(v.are_identical);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_distinct() {
        let p = IdentityProfile {
            total_properties: 50,
            matching_properties: 25,
        };
        assert_eq!(judge_identity(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__identity_criterion.rs
