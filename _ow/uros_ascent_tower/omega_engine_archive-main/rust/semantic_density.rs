// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l353__semantic_density.rs bytes=1866 sha256=068be6181f2045fe7538b66f26a07e82a141d302c6435497012026b9c482c322
//! L353 — Semantic Density
//!
//! **Operator:** Information density per symbol in a representation.
//!
//! ```text
//! ρ = I(X; Y) / |encoding|
//!
//! ρ ≥ 0.8  → Pass  (dense, efficient encoding)
//! ρ ≥ 0.4  → Warn  (sparse — room to compress)
//! ρ <  0.4  → Halt  (wasteful — mostly noise)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct DensityProfile {
    pub mutual_information: f64,
    pub encoding_length: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DensityVerdict {
    pub density: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_semantic_density(profile: &DensityProfile) -> DensityVerdict {
    let density = if profile.encoding_length > 0 {
        (profile.mutual_information / profile.encoding_length as f64).clamp(0.0, 1.0)
    } else {
        1.0
    };

    let verdict = if density >= 0.8 {
        GovernanceVerdict::Pass
    } else if density >= 0.4 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    DensityVerdict { density, verdict }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dense_encoding() {
        let p = DensityProfile {
            mutual_information: 9.0,
            encoding_length: 10,
        };
        let v = judge_semantic_density(&p);
        assert!((v.density - 0.9).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_sparse_encoding() {
        let p = DensityProfile {
            mutual_information: 3.0,
            encoding_length: 10,
        };
        let v = judge_semantic_density(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l353__semantic_density.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__semantic_density.rs bytes=1530 sha256=fe45a2dc6ce8bf4330db73ab265c05acc8bf0386603deb8fc3b9c4006d918cb0

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct DensityProfile {
    pub mutual_information: f64,
    pub encoding_length: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DensityVerdict {
    pub density: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_semantic_density(profile: &DensityProfile) -> DensityVerdict {
    let density = if profile.encoding_length > 0 {
        (profile.mutual_information / profile.encoding_length as f64).clamp(0.0, 1.0)
    } else {
        1.0
    };

    let verdict = if density >= 0.8 {
        GovernanceVerdict::Pass
    } else if density >= 0.4 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    DensityVerdict { density, verdict }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dense_encoding() {
        let p = DensityProfile {
            mutual_information: 9.0,
            encoding_length: 10,
        };
        let v = judge_semantic_density(&p);
        assert!((v.density - 0.9).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_sparse_encoding() {
        let p = DensityProfile {
            mutual_information: 3.0,
            encoding_length: 10,
        };
        let v = judge_semantic_density(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__semantic_density.rs
