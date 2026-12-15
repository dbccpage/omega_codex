// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l391__nigredo.rs bytes=2812 sha256=e2d58fd2da99cbae11db1299a28bd21f16578a85e0b1455dfef8fb2a90f9e171
//! L391 — Nigredo (Dissolution) Judge
//!
//! **Operator:** Prime factorization of a lambda's operator structure.
//!
//! In alchemy, nigredo is the blackening — the dissolution of composite
//! matter into its prime elements. Mathematically: decompose an endomorphism
//! into irreducible factors.
//!
//! ```text
//! Given: operator T on module M
//! nigredo(T) = {p₁^{e₁}, p₂^{e₂}, ...} (primary decomposition)
//!
//! If decomposition is complete → Pass
//! If partial → Warn
//! If T is already irreducible → Pass (atomically pure)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct NigredoProfile {
    /// Total operator dimensions.
    pub total_dimension: usize,
    /// Number of irreducible factors found.
    pub factors_found: usize,
    /// Sum of factor dimensions (should equal total if complete).
    pub dimension_accounted: usize,
    /// Is the operator already irreducible?
    pub is_irreducible: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NigredoVerdict {
    /// Fraction of dimension accounted for by factors.
    pub dissolution_completeness: f64,
    pub factor_count: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_nigredo(profile: &NigredoProfile) -> NigredoVerdict {
    if profile.is_irreducible {
        return NigredoVerdict {
            dissolution_completeness: 1.0,
            factor_count: 1,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let completeness = if profile.total_dimension > 0 {
        profile.dimension_accounted as f64 / profile.total_dimension as f64
    } else {
        1.0
    };

    let verdict = if completeness >= 0.95 {
        GovernanceVerdict::Pass
    } else if completeness >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    NigredoVerdict {
        dissolution_completeness: completeness,
        factor_count: profile.factors_found,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_complete_dissolution() {
        let p = NigredoProfile {
            total_dimension: 100,
            factors_found: 5,
            dimension_accounted: 100,
            is_irreducible: false,
        };
        assert_eq!(judge_nigredo(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_irreducible_atom() {
        let p = NigredoProfile {
            total_dimension: 1,
            factors_found: 1,
            dimension_accounted: 1,
            is_irreducible: true,
        };
        assert_eq!(judge_nigredo(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l391__nigredo.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__nigredo.rs bytes=1979 sha256=bcc37fd93a35358efb6413e92a2f0cee71983c9e7d7fe88edb739af6a192778e

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct NigredoProfile {
    pub total_dimension: usize,
    pub factors_found: usize,
    pub dimension_accounted: usize,
    pub is_irreducible: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NigredoVerdict {
    pub dissolution_completeness: f64,
    pub factor_count: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_nigredo(profile: &NigredoProfile) -> NigredoVerdict {
    if profile.is_irreducible {
        return NigredoVerdict {
            dissolution_completeness: 1.0,
            factor_count: 1,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let completeness = if profile.total_dimension > 0 {
        profile.dimension_accounted as f64 / profile.total_dimension as f64
    } else {
        1.0
    };

    let verdict = if completeness >= 0.95 {
        GovernanceVerdict::Pass
    } else if completeness >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    NigredoVerdict {
        dissolution_completeness: completeness,
        factor_count: profile.factors_found,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_complete_dissolution() {
        let p = NigredoProfile {
            total_dimension: 100,
            factors_found: 5,
            dimension_accounted: 100,
            is_irreducible: false,
        };
        assert_eq!(judge_nigredo(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_irreducible_atom() {
        let p = NigredoProfile {
            total_dimension: 1,
            factors_found: 1,
            dimension_accounted: 1,
            is_irreducible: true,
        };
        assert_eq!(judge_nigredo(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__nigredo.rs
