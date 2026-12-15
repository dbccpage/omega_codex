// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l397__quintessence.rs bytes=2240 sha256=5f77c2705ec6161d64ac680a5bf78bc74aaa3f8db08cacb7e11ffd8dd528f683
//! L397 — Quintessence Extraction Judge
//!
//! **Operator:** Extracts the universal invariant across all views of an operator.
//!
//! The quintessence (fifth element) is what remains invariant across all
//! representations. Mathematically: the intersection of all natural
//! transformations' fixed-point sets.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct QuintessenceProfile {
    /// Number of distinct representations examined.
    pub representations: usize,
    /// Number of invariants found across ALL representations.
    pub universal_invariants: usize,
    /// Number of invariants specific to some but not all.
    pub partial_invariants: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuintessenceVerdict {
    pub quintessence_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_quintessence(profile: &QuintessenceProfile) -> QuintessenceVerdict {
    let total = profile.universal_invariants + profile.partial_invariants;
    let ratio = if total > 0 {
        profile.universal_invariants as f64 / total as f64
    } else {
        0.0
    };

    let verdict = if ratio >= 0.7 && profile.universal_invariants >= 1 {
        GovernanceVerdict::Pass
    } else if profile.universal_invariants >= 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // No quintessence found
    };

    QuintessenceVerdict {
        quintessence_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strong_quintessence() {
        let p = QuintessenceProfile {
            representations: 5,
            universal_invariants: 3,
            partial_invariants: 1,
        };
        assert_eq!(judge_quintessence(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_no_quintessence() {
        let p = QuintessenceProfile {
            representations: 5,
            universal_invariants: 0,
            partial_invariants: 5,
        };
        assert_eq!(judge_quintessence(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l397__quintessence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__quintessence.rs bytes=1738 sha256=9438a0d85f584c37162da6efc70f55ba9c7b55987b1dd7d300ca45c96a02d2b6

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct QuintessenceProfile {
    pub representations: usize,
    pub universal_invariants: usize,
    pub partial_invariants: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuintessenceVerdict {
    pub quintessence_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_quintessence(profile: &QuintessenceProfile) -> QuintessenceVerdict {
    let total = profile.universal_invariants + profile.partial_invariants;
    let ratio = if total > 0 {
        profile.universal_invariants as f64 / total as f64
    } else {
        0.0
    };

    let verdict = if ratio >= 0.7 && profile.universal_invariants >= 1 {
        GovernanceVerdict::Pass
    } else if profile.universal_invariants >= 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt // No quintessence found
    };

    QuintessenceVerdict {
        quintessence_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strong_quintessence() {
        let p = QuintessenceProfile {
            representations: 5,
            universal_invariants: 3,
            partial_invariants: 1,
        };
        assert_eq!(judge_quintessence(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_no_quintessence() {
        let p = QuintessenceProfile {
            representations: 5,
            universal_invariants: 0,
            partial_invariants: 5,
        };
        assert_eq!(judge_quintessence(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__quintessence.rs
