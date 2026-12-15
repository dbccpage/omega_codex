// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l399__ouroboros_cycle.rs bytes=2596 sha256=23263a7ba7d3631017da910096990aa532b3924ce2167dc0ab6046b3f6ef06ec
//! L399 — Ouroboros Cycle Judge
//!
//! **Operator:** Tests if the distillation process is self-consuming (cyclic).
//!
//! The ouroboros (serpent eating its own tail) represents a process that
//! feeds on itself. In the tower: does the Alembic's output become its
//! own input in a productive way (spiral) or destructive way (infinite loop)?

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct OuroborosProfile {
    /// Is there a cycle in the distillation graph?
    pub cycle_detected: bool,
    /// Does the cycle converge (spiral down to fixed point)?
    pub convergent: bool,
    /// Cycle period (1 = trivial, > 1 = interesting).
    pub period: usize,
    /// Energy dissipated per cycle (should be decreasing).
    pub energy_per_cycle: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OuroborosVerdict {
    pub is_productive: bool,
    pub cycle_type: String,
    pub verdict: GovernanceVerdict,
}

pub fn judge_ouroboros(profile: &OuroborosProfile) -> OuroborosVerdict {
    let (is_productive, cycle_type) = if !profile.cycle_detected {
        (true, "acyclic".to_string())
    } else if profile.convergent {
        (
            true,
            format!("convergent_spiral(period={})", profile.period),
        )
    } else {
        (false, format!("infinite_loop(period={})", profile.period))
    };

    let verdict =
        if !profile.cycle_detected || (profile.convergent && profile.energy_per_cycle < 0.1) {
            GovernanceVerdict::Pass
        } else if profile.convergent {
            GovernanceVerdict::Warn
        } else {
            GovernanceVerdict::Halt
        };

    OuroborosVerdict {
        is_productive,
        cycle_type,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_convergent_spiral() {
        let p = OuroborosProfile {
            cycle_detected: true,
            convergent: true,
            period: 3,
            energy_per_cycle: 0.01,
        };
        let v = judge_ouroboros(&p);
        assert!(v.is_productive);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_infinite_loop() {
        let p = OuroborosProfile {
            cycle_detected: true,
            convergent: false,
            period: 2,
            energy_per_cycle: 1.0,
        };
        assert_eq!(judge_ouroboros(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l399__ouroboros_cycle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ouroboros_cycle.rs bytes=2008 sha256=212cb4fca3e933e577f8f7825b57b26bf19a7fb3f09cb9dd5a3ef831f5a5a47b

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct OuroborosProfile {
    pub cycle_detected: bool,
    pub convergent: bool,
    pub period: usize,
    pub energy_per_cycle: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OuroborosVerdict {
    pub is_productive: bool,
    pub cycle_type: String,
    pub verdict: GovernanceVerdict,
}

pub fn judge_ouroboros(profile: &OuroborosProfile) -> OuroborosVerdict {
    let (is_productive, cycle_type) = if !profile.cycle_detected {
        (true, "acyclic".to_string())
    } else if profile.convergent {
        (
            true,
            format!("convergent_spiral(period={})", profile.period),
        )
    } else {
        (false, format!("infinite_loop(period={})", profile.period))
    };

    let verdict =
        if !profile.cycle_detected || (profile.convergent && profile.energy_per_cycle < 0.1) {
            GovernanceVerdict::Pass
        } else if profile.convergent {
            GovernanceVerdict::Warn
        } else {
            GovernanceVerdict::Halt
        };

    OuroborosVerdict {
        is_productive,
        cycle_type,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_convergent_spiral() {
        let p = OuroborosProfile {
            cycle_detected: true,
            convergent: true,
            period: 3,
            energy_per_cycle: 0.01,
        };
        let v = judge_ouroboros(&p);
        assert!(v.is_productive);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_infinite_loop() {
        let p = OuroborosProfile {
            cycle_detected: true,
            convergent: false,
            period: 2,
            energy_per_cycle: 1.0,
        };
        assert_eq!(judge_ouroboros(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ouroboros_cycle.rs
