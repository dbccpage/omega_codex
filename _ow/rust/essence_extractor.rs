// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l351__essence_extractor.rs bytes=3964 sha256=fe73acc6ce2ccbf2035a72935ee34800034b8804f2a2eef52d4ff703d673fa35
//! L351 — Essence Extractor
//!
//! **Operator:** Kolmogorov-sufficient statistic test.
//!
//! A statistic S(x) is *sufficient* for parameter θ if the conditional
//! distribution of X given S(X) does not depend on θ. In information-theoretic
//! terms: `I(X; θ | S(X)) = 0` — all information about θ passes through S.
//!
//! ```text
//! sufficiency(S, D) = 1 - I(X; θ | S(X)) / I(X; θ)
//!
//! sufficiency ≥ 0.95 → Pass  (S captures the essence)
//! sufficiency ≥ 0.80 → Warn  (lossy but acceptable)
//! sufficiency <  0.80 → Halt  (essential information lost)
//! ```
//!
//! This is the distillation primitive: does the summary preserve what matters?

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

/// Input: a set of data features and their mutual information profile.
#[derive(Debug, Clone)]
pub struct EssenceProfile {
    /// Total mutual information I(X; θ).
    pub total_mi: f64,
    /// Residual mutual information I(X; θ | S(X)) after summarization.
    pub residual_mi: f64,
    /// Number of features in the original representation.
    pub original_dim: usize,
    /// Number of features in the summary statistic.
    pub summary_dim: usize,
}

/// Verdict from the essence extraction judge.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EssenceVerdict {
    /// Sufficiency ratio ∈ [0, 1]. 1 = perfect sufficiency.
    pub sufficiency: f64,
    /// Compression ratio = summary_dim / original_dim.
    pub compression_ratio: f64,
    /// Information efficiency = sufficiency / compression_ratio.
    pub efficiency: f64,
    /// The verdict.
    pub verdict: GovernanceVerdict,
}

/// Judge whether a summary statistic captures the essence of the data.
///
/// ```text
/// essence: EssenceProfile → EssenceVerdict
/// ```
pub fn judge_essence(profile: &EssenceProfile) -> EssenceVerdict {
    let sufficiency = if profile.total_mi > 1e-15 {
        1.0 - (profile.residual_mi / profile.total_mi).clamp(0.0, 1.0)
    } else {
        1.0 // No information to lose
    };

    let compression_ratio = if profile.original_dim > 0 {
        profile.summary_dim as f64 / profile.original_dim as f64
    } else {
        1.0
    };

    let efficiency = if compression_ratio > 1e-15 {
        sufficiency / compression_ratio
    } else {
        f64::INFINITY
    };

    let verdict = if sufficiency >= 0.95 {
        GovernanceVerdict::Pass
    } else if sufficiency >= 0.80 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    EssenceVerdict {
        sufficiency,
        compression_ratio,
        efficiency,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_sufficiency() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 0.0,
            original_dim: 100,
            summary_dim: 5,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_lossy_summarization_warns() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 1.5,
            original_dim: 100,
            summary_dim: 10,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 0.85).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }

    #[test]
    fn test_critical_loss_halts() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 5.0,
            original_dim: 50,
            summary_dim: 5,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 0.50).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l351__essence_extractor.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__essence_extractor.rs bytes=2559 sha256=d82803900444810bf0781926bb214b842ef999eaf48ca525f242053763b5cae7

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct EssenceProfile {
    pub total_mi: f64,
    pub residual_mi: f64,
    pub original_dim: usize,
    pub summary_dim: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EssenceVerdict {
    pub sufficiency: f64,
    pub compression_ratio: f64,
    pub efficiency: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_essence(profile: &EssenceProfile) -> EssenceVerdict {
    let sufficiency = if profile.total_mi > 1e-15 {
        1.0 - (profile.residual_mi / profile.total_mi).clamp(0.0, 1.0)
    } else {
        1.0 // No information to lose
    };

    let compression_ratio = if profile.original_dim > 0 {
        profile.summary_dim as f64 / profile.original_dim as f64
    } else {
        1.0
    };

    let efficiency = if compression_ratio > 1e-15 {
        sufficiency / compression_ratio
    } else {
        f64::INFINITY
    };

    let verdict = if sufficiency >= 0.95 {
        GovernanceVerdict::Pass
    } else if sufficiency >= 0.80 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    EssenceVerdict {
        sufficiency,
        compression_ratio,
        efficiency,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_sufficiency() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 0.0,
            original_dim: 100,
            summary_dim: 5,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_lossy_summarization_warns() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 1.5,
            original_dim: 100,
            summary_dim: 10,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 0.85).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }

    #[test]
    fn test_critical_loss_halts() {
        let p = EssenceProfile {
            total_mi: 10.0,
            residual_mi: 5.0,
            original_dim: 50,
            summary_dim: 5,
        };
        let v = judge_essence(&p);
        assert!((v.sufficiency - 0.50).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__essence_extractor.rs
