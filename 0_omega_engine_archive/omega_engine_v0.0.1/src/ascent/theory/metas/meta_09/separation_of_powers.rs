//! --- yaml
//! title: Separation Of Powers
//! file_name: separation_of_powers.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L415 — Separation of Powers Judge
//!
//! **Operator:** Tests if engine/lambda/meta boundaries are clean.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct SeparationProfile {
    /// Does the lambda compute math (not orchestrate)?
    pub lambda_purity: f64,
    /// Does the engine only orchestrate (not compute)?
    pub engine_purity: f64,
    /// Does the meta only observe/transform lambdas?
    pub meta_purity: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SeparationVerdict {
    pub min_purity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_separation(profile: &SeparationProfile) -> SeparationVerdict {
    let min = profile
        .lambda_purity
        .min(profile.engine_purity)
        .min(profile.meta_purity);

    let verdict = if min >= 0.9 {
        GovernanceVerdict::Pass
    } else if min >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    SeparationVerdict {
        min_purity: min,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clean_separation() {
        let p = SeparationProfile {
            lambda_purity: 0.95,
            engine_purity: 0.92,
            meta_purity: 0.98,
        };
        assert_eq!(judge_separation(&p).verdict, GovernanceVerdict::Pass);
    }
}
