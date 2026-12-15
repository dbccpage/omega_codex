// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l410__renormalization_flow.rs bytes=1740 sha256=f7d6cd7874be45b3812a4c17b7ed1be0fa94fc9e0c8fd3e6e83cc1bb1dd38e08
//! L410 — Renormalization Flow Judge
//!
//! **Operator:** Wilsonian RG flow between UV and IR regimes.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct RGProfile {
    /// Number of relevant operators (grow under RG).
    pub relevant_ops: usize,
    /// Number of irrelevant operators (shrink under RG).
    pub irrelevant_ops: usize,
    /// Number of marginal operators (stay constant).
    pub marginal_ops: usize,
    /// Does the flow reach a fixed point?
    pub has_fixed_point: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RGVerdict {
    pub predictivity: f64,
    pub has_fixed_point: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_rg_flow(profile: &RGProfile) -> RGVerdict {
    let total = (profile.relevant_ops + profile.irrelevant_ops + profile.marginal_ops).max(1);
    let predictivity = (profile.irrelevant_ops + profile.marginal_ops) as f64 / total as f64;

    let verdict = if profile.has_fixed_point && predictivity >= 0.8 {
        GovernanceVerdict::Pass
    } else if profile.has_fixed_point {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    RGVerdict {
        predictivity,
        has_fixed_point: profile.has_fixed_point,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_good_rg() {
        let p = RGProfile {
            relevant_ops: 2,
            irrelevant_ops: 8,
            marginal_ops: 1,
            has_fixed_point: true,
        };
        assert_eq!(judge_rg_flow(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l410__renormalization_flow.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__renormalization_flow.rs bytes=1417 sha256=79fa83d09052b3fde41ba448b452139c9daa407c84e18477c4dd57a282e1dfd3

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct RGProfile {
    pub relevant_ops: usize,
    pub irrelevant_ops: usize,
    pub marginal_ops: usize,
    pub has_fixed_point: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RGVerdict {
    pub predictivity: f64,
    pub has_fixed_point: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_rg_flow(profile: &RGProfile) -> RGVerdict {
    let total = (profile.relevant_ops + profile.irrelevant_ops + profile.marginal_ops).max(1);
    let predictivity = (profile.irrelevant_ops + profile.marginal_ops) as f64 / total as f64;

    let verdict = if profile.has_fixed_point && predictivity >= 0.8 {
        GovernanceVerdict::Pass
    } else if profile.has_fixed_point {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    RGVerdict {
        predictivity,
        has_fixed_point: profile.has_fixed_point,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_good_rg() {
        let p = RGProfile {
            relevant_ops: 2,
            irrelevant_ops: 8,
            marginal_ops: 1,
            has_fixed_point: true,
        };
        assert_eq!(judge_rg_flow(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__renormalization_flow.rs
