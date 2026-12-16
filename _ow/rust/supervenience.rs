// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l381__supervenience.rs bytes=2109 sha256=51d448dad9eefa93752b5ed05b68680863ebfd3fcb27529d568a9c242e2775f4
//! L381 — Supervenience Judge
//!
//! **Operator:** Tests if higher-level properties supervene on lower-level state.
//!
//! A set of properties A supervenes on B iff no two situations can differ
//! in A-properties without differing in B-properties. In the tower: higher
//! lambdas must not produce different outputs for identical lower-lambda states.
//!
//! ```text
//! supervenience = 1 - |A-differences without B-differences| / |total A-changes|
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct SupervenienceProfile {
    /// Number of A-property changes observed.
    pub total_a_changes: usize,
    /// A-changes WITHOUT corresponding B-changes (violations).
    pub orphan_a_changes: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SupervenienceVerdict {
    pub supervenience_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_supervenience(profile: &SupervenienceProfile) -> SupervenienceVerdict {
    let ratio = if profile.total_a_changes > 0 {
        1.0 - profile.orphan_a_changes as f64 / profile.total_a_changes as f64
    } else {
        1.0
    };

    let verdict = if ratio >= 0.95 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    SupervenienceVerdict {
        supervenience_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_supervenience() {
        let p = SupervenienceProfile {
            total_a_changes: 100,
            orphan_a_changes: 0,
        };
        assert_eq!(judge_supervenience(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_failed_supervenience() {
        let p = SupervenienceProfile {
            total_a_changes: 100,
            orphan_a_changes: 50,
        };
        assert_eq!(judge_supervenience(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l381__supervenience.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__supervenience.rs bytes=1522 sha256=d86ff818b6b7704ccc0b23e78c8463883f45fc86ab918c3009d5372fb4f4b492

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct SupervenienceProfile {
    pub total_a_changes: usize,
    pub orphan_a_changes: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SupervenienceVerdict {
    pub supervenience_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_supervenience(profile: &SupervenienceProfile) -> SupervenienceVerdict {
    let ratio = if profile.total_a_changes > 0 {
        1.0 - profile.orphan_a_changes as f64 / profile.total_a_changes as f64
    } else {
        1.0
    };

    let verdict = if ratio >= 0.95 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    SupervenienceVerdict {
        supervenience_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_supervenience() {
        let p = SupervenienceProfile {
            total_a_changes: 100,
            orphan_a_changes: 0,
        };
        assert_eq!(judge_supervenience(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_failed_supervenience() {
        let p = SupervenienceProfile {
            total_a_changes: 100,
            orphan_a_changes: 50,
        };
        assert_eq!(judge_supervenience(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__supervenience.rs
