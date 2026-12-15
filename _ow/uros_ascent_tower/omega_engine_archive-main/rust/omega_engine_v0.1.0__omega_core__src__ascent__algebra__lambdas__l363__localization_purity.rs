//! L363 — Localization Purity Judge
//!
//! **Operator:** Validates Ore localization S⁻¹R preserving exactness.
//!
//! ```text
//! ore_score = left_ore_condition * right_ore_condition ∈ [0, 1]
//! exactness_loss = |ker(localization)| / |module_elements|
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct LocalizationProfile {
    pub left_ore: f64,
    pub right_ore: f64,
    pub exactness_preserved: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LocalizationVerdict {
    pub ore_score: f64,
    pub exactness: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_localization(profile: &LocalizationProfile) -> LocalizationVerdict {
    let ore = profile.left_ore.min(profile.right_ore);
    let combined = ore * profile.exactness_preserved;

    let verdict = if combined >= 0.9 {
        GovernanceVerdict::Pass
    } else if combined >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    LocalizationVerdict {
        ore_score: ore,
        exactness: profile.exactness_preserved,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_commutative_ore() {
        let p = LocalizationProfile {
            left_ore: 1.0,
            right_ore: 1.0,
            exactness_preserved: 1.0,
        };
        assert_eq!(judge_localization(&p).verdict, GovernanceVerdict::Pass);
    }
}
