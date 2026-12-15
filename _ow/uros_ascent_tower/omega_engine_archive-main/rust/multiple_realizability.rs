// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l382__multiple_realizability.rs bytes=2269 sha256=1979b39be7e98ae94489e19796ef51a24139680b56000574f5a7afc063b4791c
//! L382 — Multiple Realizability Judge
//!
//! **Operator:** Tests if the same functional role has multiple implementations.
//!
//! A function type F is multiply realizable if there exist distinct
//! implementations I1, I2, ... that satisfy the same specification.
//! This is desirable — it means the abstraction captures the right level.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct RealizabilityProfile {
    /// Number of distinct implementations found for this spec.
    pub implementation_count: usize,
    /// Do all implementations pass the same test suite?
    pub all_pass_tests: bool,
    /// Maximum behavioral divergence between implementations.
    pub max_divergence: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RealizabilityVerdict {
    pub is_multiply_realizable: bool,
    pub implementation_count: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_realizability(profile: &RealizabilityProfile) -> RealizabilityVerdict {
    let is_mr = profile.implementation_count > 1 && profile.all_pass_tests;

    let verdict = if is_mr && profile.max_divergence < 0.01 {
        GovernanceVerdict::Pass
    } else if profile.implementation_count > 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // Unique implementation — fragile
    };

    RealizabilityVerdict {
        is_multiply_realizable: is_mr,
        implementation_count: profile.implementation_count,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_multiply_realizable() {
        let p = RealizabilityProfile {
            implementation_count: 3,
            all_pass_tests: true,
            max_divergence: 0.0,
        };
        assert_eq!(judge_realizability(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_single_implementation() {
        let p = RealizabilityProfile {
            implementation_count: 1,
            all_pass_tests: true,
            max_divergence: 0.0,
        };
        assert_eq!(judge_realizability(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l382__multiple_realizability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__multiple_realizability.rs bytes=1728 sha256=6f446e98696a54ff489911e62a8c8b592b2f32ed4fd9658df35cb72cf82b5553

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct RealizabilityProfile {
    pub implementation_count: usize,
    pub all_pass_tests: bool,
    pub max_divergence: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RealizabilityVerdict {
    pub is_multiply_realizable: bool,
    pub implementation_count: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_realizability(profile: &RealizabilityProfile) -> RealizabilityVerdict {
    let is_mr = profile.implementation_count > 1 && profile.all_pass_tests;

    let verdict = if is_mr && profile.max_divergence < 0.01 {
        GovernanceVerdict::Pass
    } else if profile.implementation_count > 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // Unique implementation — fragile
    };

    RealizabilityVerdict {
        is_multiply_realizable: is_mr,
        implementation_count: profile.implementation_count,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_multiply_realizable() {
        let p = RealizabilityProfile {
            implementation_count: 3,
            all_pass_tests: true,
            max_divergence: 0.0,
        };
        assert_eq!(judge_realizability(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_single_implementation() {
        let p = RealizabilityProfile {
            implementation_count: 1,
            all_pass_tests: true,
            max_divergence: 0.0,
        };
        assert_eq!(judge_realizability(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__multiple_realizability.rs
