// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l373__uncomputability_detector.rs bytes=1977 sha256=c0eafcf8ffa33dd1f5bc1dd99f371c1a83cea806772df0976c4dcff43913996d
//! L373 — Uncomputability Detector Judge
//!
//! **Operator:** Tests if a lambda's specification sits above Σ⁰₁ in the
//! arithmetic hierarchy.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ComputabilityProfile {
    /// Position in arithmetic hierarchy: 0 = computable, 1 = Σ⁰₁, 2 = Π⁰₁, etc.
    pub hierarchy_level: usize,
    /// Does the spec involve unbounded quantifiers?
    pub unbounded_quantifiers: usize,
    /// Does it reduce to the halting problem?
    pub halting_reducible: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComputabilityVerdict {
    pub hierarchy_level: usize,
    pub is_computable: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_computability(profile: &ComputabilityProfile) -> ComputabilityVerdict {
    let is_computable = profile.hierarchy_level == 0 && !profile.halting_reducible;

    let verdict = if is_computable {
        GovernanceVerdict::Pass
    } else if profile.hierarchy_level <= 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ComputabilityVerdict {
        hierarchy_level: profile.hierarchy_level,
        is_computable,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_computable() {
        let p = ComputabilityProfile {
            hierarchy_level: 0,
            unbounded_quantifiers: 0,
            halting_reducible: false,
        };
        assert_eq!(judge_computability(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_uncomputable() {
        let p = ComputabilityProfile {
            hierarchy_level: 2,
            unbounded_quantifiers: 3,
            halting_reducible: true,
        };
        assert_eq!(judge_computability(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l373__uncomputability_detector.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__uncomputability_detector.rs bytes=1626 sha256=c77e82934262ee8f76784e2e75d67e0df94539a3c2f6fb6cfd7f973809513c13

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ComputabilityProfile {
    pub hierarchy_level: usize,
    pub unbounded_quantifiers: usize,
    pub halting_reducible: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComputabilityVerdict {
    pub hierarchy_level: usize,
    pub is_computable: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_computability(profile: &ComputabilityProfile) -> ComputabilityVerdict {
    let is_computable = profile.hierarchy_level == 0 && !profile.halting_reducible;

    let verdict = if is_computable {
        GovernanceVerdict::Pass
    } else if profile.hierarchy_level <= 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ComputabilityVerdict {
        hierarchy_level: profile.hierarchy_level,
        is_computable,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_computable() {
        let p = ComputabilityProfile {
            hierarchy_level: 0,
            unbounded_quantifiers: 0,
            halting_reducible: false,
        };
        assert_eq!(judge_computability(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_uncomputable() {
        let p = ComputabilityProfile {
            hierarchy_level: 2,
            unbounded_quantifiers: 3,
            halting_reducible: true,
        };
        assert_eq!(judge_computability(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__uncomputability_detector.rs
