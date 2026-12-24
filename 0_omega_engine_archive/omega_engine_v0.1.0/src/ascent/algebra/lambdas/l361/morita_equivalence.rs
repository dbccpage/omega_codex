//! L361 — Morita Equivalence Judge
//!
//! **Operator:** Tests if two categories are Morita equivalent.
//!
//! Two rings R, S are Morita equivalent iff their module categories are
//! equivalent: Mod-R ≃ Mod-S. This is detected by the existence of a
//! progenerator: a finitely generated projective generator P in Mod-R
//! such that S ≅ End_R(P).
//!
//! ```text
//! morita_score = min(projectivity, generation, finiteness) ∈ [0, 1]
//!
//! score ≥ 0.9  → Pass  (Morita equivalent)
//! score ≥ 0.6  → Warn  (approximate equivalence)
//! score <  0.6  → Halt  (inequivalent module categories)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct MoritaProfile {
    /// Does P satisfy the projectivity condition? ∈ [0, 1]
    pub projectivity: f64,
    /// Does P generate the category? ∈ [0, 1]
    pub generation: f64,
    /// Is P finitely generated? ∈ [0, 1]
    pub finiteness: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MoritaVerdict {
    pub morita_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_morita(profile: &MoritaProfile) -> MoritaVerdict {
    let score = profile
        .projectivity
        .min(profile.generation)
        .min(profile.finiteness);

    let verdict = if score >= 0.9 {
        GovernanceVerdict::Pass
    } else if score >= 0.6 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    MoritaVerdict {
        morita_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_morita() {
        let p = MoritaProfile {
            projectivity: 1.0,
            generation: 1.0,
            finiteness: 1.0,
        };
        assert_eq!(judge_morita(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_failed_generation() {
        let p = MoritaProfile {
            projectivity: 1.0,
            generation: 0.3,
            finiteness: 1.0,
        };
        assert_eq!(judge_morita(&p).verdict, GovernanceVerdict::Halt);
    }
}
