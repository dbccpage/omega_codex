//! --- yaml
//! title: Amendment Protocol
//! file_name: amendment_protocol.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L416 — Amendment Protocol Judge
//!
//! **Operator:** Tests if a tower rule change preserves backward compatibility.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AmendmentProfile {
    /// Tests that pass under old rules.
    pub old_tests_pass: usize,
    /// Total old tests.
    pub old_tests_total: usize,
    /// New tests added.
    pub new_tests_added: usize,
    /// Does the amendment expand (additive) or contract (breaking)?
    pub is_additive: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AmendmentVerdict {
    pub backward_compat: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_amendment(profile: &AmendmentProfile) -> AmendmentVerdict {
    let compat = if profile.old_tests_total > 0 {
        profile.old_tests_pass as f64 / profile.old_tests_total as f64
    } else {
        1.0
    };

    let verdict = if compat >= 1.0 - 1e-10 && profile.is_additive {
        GovernanceVerdict::Pass
    } else if compat >= 0.95 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AmendmentVerdict {
        backward_compat: compat,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_additive_amendment() {
        let p = AmendmentProfile {
            old_tests_pass: 100,
            old_tests_total: 100,
            new_tests_added: 5,
            is_additive: true,
        };
        assert_eq!(judge_amendment(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_breaking_amendment() {
        let p = AmendmentProfile {
            old_tests_pass: 80,
            old_tests_total: 100,
            new_tests_added: 5,
            is_additive: false,
        };
        assert_eq!(judge_amendment(&p).verdict, GovernanceVerdict::Halt);
    }
}
