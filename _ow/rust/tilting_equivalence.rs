// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l370__tilting_equivalence.rs bytes=2147 sha256=fc39de27bb44f4387b33d2dca668a6813f97a6305a8f221c495268bb287bb32a
//! L370 — Tilting Equivalence Judge
//!
//! **Operator:** Validates that a tilting object T generates a derived equivalence.
//!
//! T is a tilting object if: (1) pdim(T) < ∞, (2) Ext^i(T,T) = 0 for i > 0,
//! (3) T generates D^b(A).

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TiltingProfile {
    /// Projective dimension of T (finite = good).
    pub proj_dim: Option<usize>,
    /// Max |Ext^i(T,T)| for i > 0. Should be 0.
    pub ext_vanishing: f64,
    /// Generation: does thick(T) = D^b(A)? ∈ [0, 1]
    pub generation: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TiltingVerdict {
    pub is_tilting: bool,
    pub score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_tilting(profile: &TiltingProfile) -> TiltingVerdict {
    let finite_pd = profile.proj_dim.is_some();
    let ext_ok = profile.ext_vanishing < 1e-10;
    let gen_ok = profile.generation >= 0.95;
    let is_tilting = finite_pd && ext_ok && gen_ok;

    let score = if finite_pd { 1.0 } else { 0.0 }
        * (1.0 - profile.ext_vanishing.min(1.0))
        * profile.generation;

    let verdict = if is_tilting {
        GovernanceVerdict::Pass
    } else if score >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    TiltingVerdict {
        is_tilting,
        score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tilting_object() {
        let p = TiltingProfile {
            proj_dim: Some(2),
            ext_vanishing: 0.0,
            generation: 1.0,
        };
        let v = judge_tilting(&p);
        assert!(v.is_tilting);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_non_tilting() {
        let p = TiltingProfile {
            proj_dim: None,
            ext_vanishing: 0.5,
            generation: 0.3,
        };
        assert_eq!(judge_tilting(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l370__tilting_equivalence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__tilting_equivalence.rs bytes=1744 sha256=d9ea5edc2b45a9d8b72b35d57cad100017ef08bcd70ae306c8f1e8253d73edac

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TiltingProfile {
    pub proj_dim: Option<usize>,
    pub ext_vanishing: f64,
    pub generation: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TiltingVerdict {
    pub is_tilting: bool,
    pub score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_tilting(profile: &TiltingProfile) -> TiltingVerdict {
    let finite_pd = profile.proj_dim.is_some();
    let ext_ok = profile.ext_vanishing < 1e-10;
    let gen_ok = profile.generation >= 0.95;
    let is_tilting = finite_pd && ext_ok && gen_ok;

    let score = if finite_pd { 1.0 } else { 0.0 }
        * (1.0 - profile.ext_vanishing.min(1.0))
        * profile.generation;

    let verdict = if is_tilting {
        GovernanceVerdict::Pass
    } else if score >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    TiltingVerdict {
        is_tilting,
        score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tilting_object() {
        let p = TiltingProfile {
            proj_dim: Some(2),
            ext_vanishing: 0.0,
            generation: 1.0,
        };
        let v = judge_tilting(&p);
        assert!(v.is_tilting);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_non_tilting() {
        let p = TiltingProfile {
            proj_dim: None,
            ext_vanishing: 0.5,
            generation: 0.3,
        };
        assert_eq!(judge_tilting(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__tilting_equivalence.rs
