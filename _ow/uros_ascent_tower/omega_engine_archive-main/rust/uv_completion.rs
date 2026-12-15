// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l412__uv_completion.rs bytes=1785 sha256=b90999a71eb564b6e3ccf3feca5bd865940950c12f9a4ef87b53a74d04113aa7
//! L412 — UV Completion Judge
//!
//! **Operator:** Tests if a lambda has a well-defined high-energy completion.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct UVProfile {
    /// Does the theory remain well-defined as energy → ∞?
    pub asymptotically_free: bool,
    /// Does the theory reach a UV fixed point?
    pub has_uv_fixed_point: bool,
    /// Landau pole energy (if exists). None = no pole.
    pub landau_pole: Option<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UVVerdict {
    pub is_uv_complete: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_uv_completion(profile: &UVProfile) -> UVVerdict {
    let complete = profile.asymptotically_free || profile.has_uv_fixed_point;

    let verdict = if complete && profile.landau_pole.is_none() {
        GovernanceVerdict::Pass
    } else if complete {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    UVVerdict {
        is_uv_complete: complete,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_asymptotic_freedom() {
        let p = UVProfile {
            asymptotically_free: true,
            has_uv_fixed_point: false,
            landau_pole: None,
        };
        assert_eq!(judge_uv_completion(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_landau_pole() {
        let p = UVProfile {
            asymptotically_free: false,
            has_uv_fixed_point: false,
            landau_pole: Some(1e15),
        };
        assert_eq!(judge_uv_completion(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l412__uv_completion.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__uv_completion.rs bytes=1496 sha256=2630b624de986843832029ae0611c29bb1fb987634bb34a50b51f73c410626f1

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct UVProfile {
    pub asymptotically_free: bool,
    pub has_uv_fixed_point: bool,
    pub landau_pole: Option<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UVVerdict {
    pub is_uv_complete: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_uv_completion(profile: &UVProfile) -> UVVerdict {
    let complete = profile.asymptotically_free || profile.has_uv_fixed_point;

    let verdict = if complete && profile.landau_pole.is_none() {
        GovernanceVerdict::Pass
    } else if complete {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    UVVerdict {
        is_uv_complete: complete,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_asymptotic_freedom() {
        let p = UVProfile {
            asymptotically_free: true,
            has_uv_fixed_point: false,
            landau_pole: None,
        };
        assert_eq!(judge_uv_completion(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_landau_pole() {
        let p = UVProfile {
            asymptotically_free: false,
            has_uv_fixed_point: false,
            landau_pole: Some(1e15),
        };
        assert_eq!(judge_uv_completion(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__uv_completion.rs
