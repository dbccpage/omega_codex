// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l398__philosophers_stone.rs bytes=1949 sha256=232e5b805a58be93681a93c6d66ca7a07b7136237f9e5692b6bd852f525d9b1f
//! L398 — Philosopher's Stone Judge
//!
//! **Operator:** Fixed-point of the Alembic itself: Alembic(λ) = λ.
//!
//! The Philosopher's Stone is a lambda that is invariant under the entire
//! distillation process. It is already maximally distilled — applying
//! Nigredo→Albedo→Citrinitas→Rubedo changes nothing.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct StoneProfile {
    /// Distance between λ and Alembic(λ).
    pub alembic_distance: f64,
    /// Number of Alembic applications to reach fixed point.
    pub alembic_iterations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StoneVerdict {
    pub is_fixed_point: bool,
    pub distance: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_stone(profile: &StoneProfile) -> StoneVerdict {
    let is_fp = profile.alembic_distance < 1e-10;

    let verdict = if is_fp {
        GovernanceVerdict::Pass // The Stone is found
    } else if profile.alembic_distance < 0.1 {
        GovernanceVerdict::Warn // Near the Stone
    } else {
        GovernanceVerdict::Halt // Not a fixed point
    };

    StoneVerdict {
        is_fixed_point: is_fp,
        distance: profile.alembic_distance,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fixed_point() {
        let p = StoneProfile {
            alembic_distance: 0.0,
            alembic_iterations: 0,
        };
        let v = judge_stone(&p);
        assert!(v.is_fixed_point);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_not_fixed_point() {
        let p = StoneProfile {
            alembic_distance: 1.0,
            alembic_iterations: 100,
        };
        assert_eq!(judge_stone(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l398__philosophers_stone.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__philosophers_stone.rs bytes=1508 sha256=5d2dc6f3c8e26e98b02be1341e8160e1991a599bd3eeb45797c471033ae49f6f

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct StoneProfile {
    pub alembic_distance: f64,
    pub alembic_iterations: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StoneVerdict {
    pub is_fixed_point: bool,
    pub distance: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_stone(profile: &StoneProfile) -> StoneVerdict {
    let is_fp = profile.alembic_distance < 1e-10;

    let verdict = if is_fp {
        GovernanceVerdict::Pass // The Stone is found
    } else if profile.alembic_distance < 0.1 {
        GovernanceVerdict::Warn // Near the Stone
    } else {
        GovernanceVerdict::Halt // Not a fixed point
    };

    StoneVerdict {
        is_fixed_point: is_fp,
        distance: profile.alembic_distance,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fixed_point() {
        let p = StoneProfile {
            alembic_distance: 0.0,
            alembic_iterations: 0,
        };
        let v = judge_stone(&p);
        assert!(v.is_fixed_point);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_not_fixed_point() {
        let p = StoneProfile {
            alembic_distance: 1.0,
            alembic_iterations: 100,
        };
        assert_eq!(judge_stone(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__philosophers_stone.rs
