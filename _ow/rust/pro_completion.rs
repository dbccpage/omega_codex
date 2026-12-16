// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l367__pro_completion.rs bytes=1497 sha256=54017f2cf605b18c15e8f1768d1e3cf16da32217a8b82b6b85bdebc9598b5440
//! L367 — Pro-Completion Judge
//!
//! **Operator:** Dual of Ind-completion — tests cofiltered limit completion.
//!
//! Pro(C) = Ind(C^op)^op. Tests if the pro-object representation
//! is a valid cofiltered limit of representables.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ProProfile {
    pub fully_faithful: f64,
    pub cofiltered_limit_valid: f64,
    pub representable_coverage: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProVerdict {
    pub completion_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_pro_completion(profile: &ProProfile) -> ProVerdict {
    let score = profile
        .fully_faithful
        .min(profile.cofiltered_limit_valid)
        .min(profile.representable_coverage);

    let verdict = if score >= 0.95 {
        GovernanceVerdict::Pass
    } else if score >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ProVerdict {
        completion_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_pro() {
        let p = ProProfile {
            fully_faithful: 1.0,
            cofiltered_limit_valid: 1.0,
            representable_coverage: 0.96,
        };
        assert_eq!(judge_pro_completion(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l367__pro_completion.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pro_completion.rs bytes=1252 sha256=8670d16a215fda94c6d9956e203b2c8214ef281910c1579fa6cd51d4c639e52e

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ProProfile {
    pub fully_faithful: f64,
    pub cofiltered_limit_valid: f64,
    pub representable_coverage: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProVerdict {
    pub completion_score: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_pro_completion(profile: &ProProfile) -> ProVerdict {
    let score = profile
        .fully_faithful
        .min(profile.cofiltered_limit_valid)
        .min(profile.representable_coverage);

    let verdict = if score >= 0.95 {
        GovernanceVerdict::Pass
    } else if score >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ProVerdict {
        completion_score: score,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_pro() {
        let p = ProProfile {
            fully_faithful: 1.0,
            cofiltered_limit_valid: 1.0,
            representable_coverage: 0.96,
        };
        assert_eq!(judge_pro_completion(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pro_completion.rs
