// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l372__expressibility_horizon.rs bytes=2109 sha256=72266e47d447edf262fd70e8199d06f13b53d3d2e3fff25d3507723b1e103262
//! L372 — Expressibility Horizon Judge
//!
//! **Operator:** Wittgenstein depth — can this be said, or only shown?
//!
//! Measures the ratio of formally expressible properties to total
//! observed properties. Properties that can only be "shown" (demonstrated
//! but not stated) are at the boundary of expressibility.
//!
//! ```text
//! expressibility = |sayable| / (|sayable| + |showable|)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ExpressibilityProfile {
    /// Properties that can be formally stated in the logic.
    pub sayable: usize,
    /// Properties that can be demonstrated but not stated.
    pub showable_only: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExpressibilityVerdict {
    pub expressibility_ratio: f64,
    pub total_properties: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_expressibility(profile: &ExpressibilityProfile) -> ExpressibilityVerdict {
    let total = profile.sayable + profile.showable_only;
    let ratio = if total > 0 {
        profile.sayable as f64 / total as f64
    } else {
        1.0
    };

    let verdict = if ratio >= 0.9 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ExpressibilityVerdict {
        expressibility_ratio: ratio,
        total_properties: total,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fully_expressible() {
        let p = ExpressibilityProfile {
            sayable: 20,
            showable_only: 0,
        };
        assert_eq!(judge_expressibility(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mostly_inexpressible() {
        let p = ExpressibilityProfile {
            sayable: 2,
            showable_only: 18,
        };
        assert_eq!(judge_expressibility(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l372__expressibility_horizon.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__expressibility_horizon.rs bytes=1568 sha256=6d27dd3355a744fc9705a01579e5aca58ba24a30e79b42435130a45df1b98080

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ExpressibilityProfile {
    pub sayable: usize,
    pub showable_only: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExpressibilityVerdict {
    pub expressibility_ratio: f64,
    pub total_properties: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_expressibility(profile: &ExpressibilityProfile) -> ExpressibilityVerdict {
    let total = profile.sayable + profile.showable_only;
    let ratio = if total > 0 {
        profile.sayable as f64 / total as f64
    } else {
        1.0
    };

    let verdict = if ratio >= 0.9 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ExpressibilityVerdict {
        expressibility_ratio: ratio,
        total_properties: total,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fully_expressible() {
        let p = ExpressibilityProfile {
            sayable: 20,
            showable_only: 0,
        };
        assert_eq!(judge_expressibility(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mostly_inexpressible() {
        let p = ExpressibilityProfile {
            sayable: 2,
            showable_only: 18,
        };
        assert_eq!(judge_expressibility(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__expressibility_horizon.rs
