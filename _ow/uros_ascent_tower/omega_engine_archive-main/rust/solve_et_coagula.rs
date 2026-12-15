// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l396__solve_et_coagula.rs bytes=1951 sha256=53ae0588669859fce2787355a446342e4f50e6344d8c95d2860f87d334398a30
//! L396 — Solve et Coagula Judge
//!
//! **Operator:** Dissolution-recrystallization cycle completeness.
//!
//! Tests: if we dissolve (nigredo) then purify (albedo) then synthesize
//! (rubedo), do we recover the original operator? This is the adjunction
//! unit/counit test for the Alembic.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CycleProfile {
    /// Distance between original and reconstructed operator.
    pub reconstruction_error: f64,
    /// Number of full cycles completed.
    pub cycles_completed: usize,
    /// Does the cycle converge? (error decreasing with iterations)
    pub converging: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CycleVerdict {
    pub reconstruction_fidelity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_cycle(profile: &CycleProfile) -> CycleVerdict {
    let fidelity = 1.0 - profile.reconstruction_error.clamp(0.0, 1.0);

    let verdict = if fidelity >= 0.95 && profile.converging {
        GovernanceVerdict::Pass
    } else if fidelity >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CycleVerdict {
        reconstruction_fidelity: fidelity,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_cycle() {
        let p = CycleProfile {
            reconstruction_error: 0.0,
            cycles_completed: 1,
            converging: true,
        };
        assert_eq!(judge_cycle(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_lossy_cycle() {
        let p = CycleProfile {
            reconstruction_error: 0.5,
            cycles_completed: 3,
            converging: false,
        };
        assert_eq!(judge_cycle(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l396__solve_et_coagula.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__solve_et_coagula.rs bytes=1473 sha256=2a0fa8b06046fe95ce7a77d282af5264428eab3f5d6bfbbb9d1ec508b798e0f0

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CycleProfile {
    pub reconstruction_error: f64,
    pub cycles_completed: usize,
    pub converging: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CycleVerdict {
    pub reconstruction_fidelity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_cycle(profile: &CycleProfile) -> CycleVerdict {
    let fidelity = 1.0 - profile.reconstruction_error.clamp(0.0, 1.0);

    let verdict = if fidelity >= 0.95 && profile.converging {
        GovernanceVerdict::Pass
    } else if fidelity >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CycleVerdict {
        reconstruction_fidelity: fidelity,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_cycle() {
        let p = CycleProfile {
            reconstruction_error: 0.0,
            cycles_completed: 1,
            converging: true,
        };
        assert_eq!(judge_cycle(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_lossy_cycle() {
        let p = CycleProfile {
            reconstruction_error: 0.5,
            cycles_completed: 3,
            converging: false,
        };
        assert_eq!(judge_cycle(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__solve_et_coagula.rs
