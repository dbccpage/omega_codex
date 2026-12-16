// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l356__learnability.rs bytes=2081 sha256=ccf9cf349d2d6661e6cc741af11e36b96a6d805339b7fc5233d5cecced7ca2ef
//! L356 — Learnability Judge
//!
//! **Operator:** PAC-Bayes bound generalization.
//!
//! ```text
//! sample_complexity = (VC_dim * ln(1/ε) + ln(1/δ)) / ε
//!
//! complexity ≤ 1000  → Pass  (learnable)
//! complexity ≤ 10000 → Warn  (expensive)
//! complexity > 10000 → Halt  (practically unlearnable)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct LearnabilityProfile {
    /// VC-dimension or Rademacher complexity.
    pub vc_dim: f64,
    /// Desired accuracy ε.
    pub epsilon: f64,
    /// Confidence parameter δ.
    pub delta: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LearnabilityVerdict {
    pub sample_complexity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_learnability(profile: &LearnabilityProfile) -> LearnabilityVerdict {
    let eps = profile.epsilon.max(1e-10);
    let del = profile.delta.max(1e-10);
    let complexity = (profile.vc_dim * (1.0 / eps).ln() + (1.0 / del).ln()) / eps;

    let verdict = if complexity <= 1000.0 {
        GovernanceVerdict::Pass
    } else if complexity <= 10000.0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    LearnabilityVerdict {
        sample_complexity: complexity,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_learnable() {
        let p = LearnabilityProfile {
            vc_dim: 5.0,
            epsilon: 0.1,
            delta: 0.05,
        };
        let v = judge_learnability(&p);
        assert!(v.sample_complexity < 10000.0);
    }

    #[test]
    fn test_high_complexity_warns() {
        let p = LearnabilityProfile {
            vc_dim: 100.0,
            epsilon: 0.01,
            delta: 0.001,
        };
        let v = judge_learnability(&p);
        assert!(v.sample_complexity > 10000.0);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l356__learnability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__learnability.rs bytes=1631 sha256=7bf0543740f1635cc376d12eba4b9816bc3c3642ef3ec81fa3e4169fe7a16306

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct LearnabilityProfile {
    pub vc_dim: f64,
    pub epsilon: f64,
    pub delta: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LearnabilityVerdict {
    pub sample_complexity: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_learnability(profile: &LearnabilityProfile) -> LearnabilityVerdict {
    let eps = profile.epsilon.max(1e-10);
    let del = profile.delta.max(1e-10);
    let complexity = (profile.vc_dim * (1.0 / eps).ln() + (1.0 / del).ln()) / eps;

    let verdict = if complexity <= 1000.0 {
        GovernanceVerdict::Pass
    } else if complexity <= 10000.0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    LearnabilityVerdict {
        sample_complexity: complexity,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_learnable() {
        let p = LearnabilityProfile {
            vc_dim: 5.0,
            epsilon: 0.1,
            delta: 0.05,
        };
        let v = judge_learnability(&p);
        assert!(v.sample_complexity < 10000.0);
    }

    #[test]
    fn test_high_complexity_warns() {
        let p = LearnabilityProfile {
            vc_dim: 100.0,
            epsilon: 0.01,
            delta: 0.001,
        };
        let v = judge_learnability(&p);
        assert!(v.sample_complexity > 10000.0);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__learnability.rs
