//! L374 — Ordinal Analysis Judge
//!
//! **Operator:** Proof-theoretic ordinal of a lambda's logical strength.
//!
//! Each formal system T has a proof-theoretic ordinal |T| — the supremum
//! of order types of primitive recursive well-orderings provably well-ordered
//! in T. PA has ε₀, ATR₀ has Γ₀, etc.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

/// Cantor normal form representation of an ordinal below ε₀.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrdinalBound {
    /// Veblen function index (0 = ω^α, 1 = ε_α, 2 = Γ_α, ...).
    pub veblen_level: usize,
    /// Subscript of the Veblen function.
    pub subscript: usize,
}

#[derive(Debug, Clone)]
pub struct OrdinalProfile {
    /// Proof-theoretic ordinal of the system.
    pub ordinal: OrdinalBound,
    /// Allowed maximum ordinal for this tier.
    pub tier_limit: OrdinalBound,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrdinalVerdict {
    pub ordinal: OrdinalBound,
    pub within_tier: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_ordinal(profile: &OrdinalProfile) -> OrdinalVerdict {
    let within = profile.ordinal.veblen_level <= profile.tier_limit.veblen_level
        && (profile.ordinal.veblen_level < profile.tier_limit.veblen_level
            || profile.ordinal.subscript <= profile.tier_limit.subscript);

    let verdict = if within {
        GovernanceVerdict::Pass
    } else if profile.ordinal.veblen_level <= profile.tier_limit.veblen_level + 1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    OrdinalVerdict {
        ordinal: profile.ordinal.clone(),
        within_tier: within,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_within_bounds() {
        let p = OrdinalProfile {
            ordinal: OrdinalBound {
                veblen_level: 0,
                subscript: 0,
            }, // ω
            tier_limit: OrdinalBound {
                veblen_level: 1,
                subscript: 0,
            }, // ε₀
        };
        assert_eq!(judge_ordinal(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_exceeds_bounds() {
        let p = OrdinalProfile {
            ordinal: OrdinalBound {
                veblen_level: 3,
                subscript: 0,
            },
            tier_limit: OrdinalBound {
                veblen_level: 1,
                subscript: 0,
            },
        };
        assert_eq!(judge_ordinal(&p).verdict, GovernanceVerdict::Halt);
    }
}
