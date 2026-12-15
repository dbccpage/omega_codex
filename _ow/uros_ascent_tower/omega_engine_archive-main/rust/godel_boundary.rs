// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l371__godel_boundary.rs bytes=2563 sha256=e5c25b05b2392dfb15b9091a160136d2d39da69ca75fb6f8bdfe4fcafe2badf2
//! L371 — Gödel Boundary Judge
//!
//! **Operator:** Detects when a lambda tries to prove its own consistency.
//!
//! By Gödel's second incompleteness theorem, no consistent system T ⊇ PA
//! can prove Con(T). This judge monitors: does a lambda's proof attempt
//! reference its own consistency statement?
//!
//! ```text
//! self_ref_depth = max depth of self-referential proof chains
//!
//! depth = 0     → Pass  (no self-reference)
//! depth ≤ 2     → Warn  (benign self-reference, e.g. reflection)
//! depth > 2     → Halt  (Gödelian boundary crossed)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct GodelProfile {
    /// Maximum depth of self-referential proof chains.
    pub self_ref_depth: usize,
    /// Does the proof reference Con(T) for its own theory T?
    pub references_own_consistency: bool,
    /// Gödel number of the fixed-point sentence (if found).
    pub fixed_point_number: Option<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GodelVerdict {
    pub self_ref_depth: usize,
    pub boundary_crossed: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_godel_boundary(profile: &GodelProfile) -> GodelVerdict {
    let boundary_crossed = profile.references_own_consistency || profile.self_ref_depth > 2;

    let verdict = if profile.self_ref_depth == 0 && !profile.references_own_consistency {
        GovernanceVerdict::Pass
    } else if profile.self_ref_depth <= 2 && !profile.references_own_consistency {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    GodelVerdict {
        self_ref_depth: profile.self_ref_depth,
        boundary_crossed,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_no_self_reference() {
        let p = GodelProfile {
            self_ref_depth: 0,
            references_own_consistency: false,
            fixed_point_number: None,
        };
        assert_eq!(judge_godel_boundary(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_consistency_proof_halts() {
        let p = GodelProfile {
            self_ref_depth: 1,
            references_own_consistency: true,
            fixed_point_number: Some(42),
        };
        let v = judge_godel_boundary(&p);
        assert!(v.boundary_crossed);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l371__godel_boundary.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__godel_boundary.rs bytes=1783 sha256=111bb0b0b13852b386902243cb63fb2c32109dc198c3e2ed9361f1c9241f26da

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct GodelProfile {
    pub self_ref_depth: usize,
    pub references_own_consistency: bool,
    pub fixed_point_number: Option<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GodelVerdict {
    pub self_ref_depth: usize,
    pub boundary_crossed: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_godel_boundary(profile: &GodelProfile) -> GodelVerdict {
    let boundary_crossed = profile.references_own_consistency || profile.self_ref_depth > 2;

    let verdict = if profile.self_ref_depth == 0 && !profile.references_own_consistency {
        GovernanceVerdict::Pass
    } else if profile.self_ref_depth <= 2 && !profile.references_own_consistency {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    GodelVerdict {
        self_ref_depth: profile.self_ref_depth,
        boundary_crossed,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_no_self_reference() {
        let p = GodelProfile {
            self_ref_depth: 0,
            references_own_consistency: false,
            fixed_point_number: None,
        };
        assert_eq!(judge_godel_boundary(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_consistency_proof_halts() {
        let p = GodelProfile {
            self_ref_depth: 1,
            references_own_consistency: true,
            fixed_point_number: Some(42),
        };
        let v = judge_godel_boundary(&p);
        assert!(v.boundary_crossed);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__godel_boundary.rs
