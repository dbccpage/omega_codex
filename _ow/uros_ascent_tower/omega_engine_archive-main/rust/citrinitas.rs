// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l393__citrinitas.rs bytes=1940 sha256=c63180525631e54df1c6648dd90a9cb8a46023b3609b446624b31b008205e612
//! L393 — Citrinitas (Illumination) Judge
//!
//! **Operator:** Identifies a lambda's role in the tower's telos.
//!
//! After dissolution and purification, citrinitas asks: what is this
//! operator FOR? It measures teleological alignment — how well the
//! lambda serves the tower's overall purpose.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CitrinitasProfile {
    /// Number of tower goals this lambda contributes to.
    pub goals_served: usize,
    /// Total tower goals.
    pub total_goals: usize,
    /// Strength of contribution to its primary goal ∈ [0, 1].
    pub primary_contribution: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CitrinitasVerdict {
    pub purpose_clarity: f64,
    pub coverage: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_citrinitas(profile: &CitrinitasProfile) -> CitrinitasVerdict {
    let coverage = if profile.total_goals > 0 {
        profile.goals_served as f64 / profile.total_goals as f64
    } else {
        0.0
    };

    // Purpose is clear if contribution is strong AND focused
    let clarity = profile.primary_contribution * (1.0 - coverage * 0.5);

    let verdict = if clarity >= 0.7 {
        GovernanceVerdict::Pass
    } else if clarity >= 0.4 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CitrinitasVerdict {
        purpose_clarity: clarity,
        coverage,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clear_purpose() {
        let p = CitrinitasProfile {
            goals_served: 1,
            total_goals: 10,
            primary_contribution: 0.95,
        };
        let v = judge_citrinitas(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l393__citrinitas.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__citrinitas.rs bytes=1410 sha256=7e4065685f8841b412630496db677765bddb1a3efe85bf0e4735e80037f561a8

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CitrinitasProfile {
    pub goals_served: usize,
    pub total_goals: usize,
    pub primary_contribution: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CitrinitasVerdict {
    pub purpose_clarity: f64,
    pub coverage: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_citrinitas(profile: &CitrinitasProfile) -> CitrinitasVerdict {
    let coverage = if profile.total_goals > 0 {
        profile.goals_served as f64 / profile.total_goals as f64
    } else {
        0.0
    };

    let clarity = profile.primary_contribution * (1.0 - coverage * 0.5);

    let verdict = if clarity >= 0.7 {
        GovernanceVerdict::Pass
    } else if clarity >= 0.4 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CitrinitasVerdict {
        purpose_clarity: clarity,
        coverage,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clear_purpose() {
        let p = CitrinitasProfile {
            goals_served: 1,
            total_goals: 10,
            primary_contribution: 0.95,
        };
        let v = judge_citrinitas(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__citrinitas.rs
