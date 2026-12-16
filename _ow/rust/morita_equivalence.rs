// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l361__morita_equivalence.rs bytes=2233 sha256=683e3a30c957dd1b9a8d814ff51134e6b865a18d0cb77b1a876166fafa696ac6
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l361__morita_equivalence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__morita_equivalence.rs bytes=1437 sha256=af321e42d0b0971854f87d23592e586a04a55c3e16ce549bd1b98af21e1c2e94

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct MoritaProfile {
    pub projectivity: f64,
    pub generation: f64,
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
// --- end source: omega_engine_v0.0.1__.oe_legacy__morita_equivalence.rs
