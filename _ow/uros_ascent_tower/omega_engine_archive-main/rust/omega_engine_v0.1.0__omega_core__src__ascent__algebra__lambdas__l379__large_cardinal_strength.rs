//! L379 — Large Cardinal Strength Judge
//!
//! **Operator:** Measures the consistency strength required by a lambda's axioms.
//!
//! Large cardinal axioms form a linear hierarchy of consistency strength:
//! inaccessible < Mahlo < measurable < supercompact < ...

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum CardinalStrength {
    ZFC,
    Inaccessible,
    Mahlo,
    Measurable,
    Supercompact,
    Extendible,
    Vopenka,
    Rank0,
}

#[derive(Debug, Clone)]
pub struct CardinalProfile {
    /// Strength required by the lambda.
    pub required: CardinalStrength,
    /// Maximum strength allowed for this tier.
    pub tier_limit: CardinalStrength,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CardinalVerdict {
    pub required: CardinalStrength,
    pub within_limit: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_cardinal_strength(profile: &CardinalProfile) -> CardinalVerdict {
    let within = profile.required <= profile.tier_limit;

    let verdict = if within {
        GovernanceVerdict::Pass
    } else if (profile.required as u8) <= (profile.tier_limit as u8) + 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CardinalVerdict {
        required: profile.required,
        within_limit: within,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_within_limit() {
        let p = CardinalProfile {
            required: CardinalStrength::Measurable,
            tier_limit: CardinalStrength::Supercompact,
        };
        assert_eq!(judge_cardinal_strength(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_exceeds_limit() {
        let p = CardinalProfile {
            required: CardinalStrength::Vopenka,
            tier_limit: CardinalStrength::Inaccessible,
        };
        assert_eq!(judge_cardinal_strength(&p).verdict, GovernanceVerdict::Halt);
    }
}
