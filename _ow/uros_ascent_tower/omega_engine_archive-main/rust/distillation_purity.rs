// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l354__distillation_purity.rs bytes=2705 sha256=b76accd9b16d0e1c29d44d2df59a4c97ea28ae46fac93ca203cf7331322d9528
//! L354 — Distillation Purity
//!
//! **Operator:** Tests if a functor F preserves exactly the essential structure.
//!
//! ```text
//! purity = 1 - |ker(F) ∩ essential| / |essential|
//!
//! purity ≥ 0.95 → Pass  (clean distillation)
//! purity ≥ 0.80 → Warn  (some essential lost)
//! purity <  0.80 → Halt  (destroying essence)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct DistillationProfile {
    /// Total number of essential properties.
    pub essential_count: usize,
    /// Number of essential properties killed by the functor.
    pub essential_killed: usize,
    /// Number of non-essential properties killed (desired).
    pub noise_killed: usize,
    /// Total non-essential properties.
    pub noise_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DistillationVerdict {
    /// Purity ratio ∈ [0, 1]. 1 = no essential structure destroyed.
    pub purity: f64,
    /// Selectivity: fraction of noise removed.
    pub selectivity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_distillation(profile: &DistillationProfile) -> DistillationVerdict {
    let purity = if profile.essential_count > 0 {
        1.0 - profile.essential_killed as f64 / profile.essential_count as f64
    } else {
        1.0
    };

    let selectivity = if profile.noise_count > 0 {
        profile.noise_killed as f64 / profile.noise_count as f64
    } else {
        1.0
    };

    let verdict = if purity >= 0.95 {
        GovernanceVerdict::Pass
    } else if purity >= 0.80 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    DistillationVerdict {
        purity,
        selectivity,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clean_distillation() {
        let p = DistillationProfile {
            essential_count: 20,
            essential_killed: 0,
            noise_count: 80,
            noise_killed: 75,
        };
        let v = judge_distillation(&p);
        assert!((v.purity - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_destructive_distillation() {
        let p = DistillationProfile {
            essential_count: 10,
            essential_killed: 5,
            noise_count: 90,
            noise_killed: 90,
        };
        let v = judge_distillation(&p);
        assert!((v.purity - 0.5).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l354__distillation_purity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__distillation_purity.rs bytes=2006 sha256=666fd6d3adce8c072c3076d357c918fdfb59b9e03ae1e17c738f9e22c0b90ee6

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct DistillationProfile {
    pub essential_count: usize,
    pub essential_killed: usize,
    pub noise_killed: usize,
    pub noise_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DistillationVerdict {
    pub purity: f64,
    pub selectivity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_distillation(profile: &DistillationProfile) -> DistillationVerdict {
    let purity = if profile.essential_count > 0 {
        1.0 - profile.essential_killed as f64 / profile.essential_count as f64
    } else {
        1.0
    };

    let selectivity = if profile.noise_count > 0 {
        profile.noise_killed as f64 / profile.noise_count as f64
    } else {
        1.0
    };

    let verdict = if purity >= 0.95 {
        GovernanceVerdict::Pass
    } else if purity >= 0.80 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    DistillationVerdict {
        purity,
        selectivity,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clean_distillation() {
        let p = DistillationProfile {
            essential_count: 20,
            essential_killed: 0,
            noise_count: 80,
            noise_killed: 75,
        };
        let v = judge_distillation(&p);
        assert!((v.purity - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_destructive_distillation() {
        let p = DistillationProfile {
            essential_count: 10,
            essential_killed: 5,
            noise_count: 90,
            noise_killed: 90,
        };
        let v = judge_distillation(&p);
        assert!((v.purity - 0.5).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__distillation_purity.rs
