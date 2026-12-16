// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l355__cognitive_load.rs bytes=2044 sha256=e73158105227b482f523213ff81202c7f4e28198416abce0d867a0fd81339b72
//! L355 — Cognitive Load Judge
//!
//! **Operator:** Miller's Law — the 7±2 capacity limit applied to lambda composition chains.
//!
//! ```text
//! load = active_dependencies + nesting_depth * 0.5
//!
//! load ≤ 7  → Pass  (within human working memory)
//! load ≤ 9  → Warn  (at capacity limit)
//! load >  9  → Halt  (exceeds cognitive budget — decompose)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CognitiveProfile {
    pub active_dependencies: usize,
    pub nesting_depth: usize,
    pub simultaneous_abstractions: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveVerdict {
    pub load: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_cognitive_load(profile: &CognitiveProfile) -> CognitiveVerdict {
    let load = profile.active_dependencies as f64
        + profile.nesting_depth as f64 * 0.5
        + profile.simultaneous_abstractions as f64 * 0.3;

    let verdict = if load <= 7.0 {
        GovernanceVerdict::Pass
    } else if load <= 9.0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CognitiveVerdict { load, verdict }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_composition() {
        let p = CognitiveProfile {
            active_dependencies: 3,
            nesting_depth: 2,
            simultaneous_abstractions: 1,
        };
        let v = judge_cognitive_load(&p);
        assert!(v.load <= 7.0);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_overloaded_halts() {
        let p = CognitiveProfile {
            active_dependencies: 8,
            nesting_depth: 4,
            simultaneous_abstractions: 3,
        };
        let v = judge_cognitive_load(&p);
        assert!(v.load > 9.0);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l355__cognitive_load.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cognitive_load.rs bytes=1649 sha256=8d7b503b51fe686d71e5a924a9a8d4c1f8a3e865c8c0aa5f45889f64d8d22ba3

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CognitiveProfile {
    pub active_dependencies: usize,
    pub nesting_depth: usize,
    pub simultaneous_abstractions: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveVerdict {
    pub load: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_cognitive_load(profile: &CognitiveProfile) -> CognitiveVerdict {
    let load = profile.active_dependencies as f64
        + profile.nesting_depth as f64 * 0.5
        + profile.simultaneous_abstractions as f64 * 0.3;

    let verdict = if load <= 7.0 {
        GovernanceVerdict::Pass
    } else if load <= 9.0 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CognitiveVerdict { load, verdict }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_composition() {
        let p = CognitiveProfile {
            active_dependencies: 3,
            nesting_depth: 2,
            simultaneous_abstractions: 1,
        };
        let v = judge_cognitive_load(&p);
        assert!(v.load <= 7.0);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_overloaded_halts() {
        let p = CognitiveProfile {
            active_dependencies: 8,
            nesting_depth: 4,
            simultaneous_abstractions: 3,
        };
        let v = judge_cognitive_load(&p);
        assert!(v.load > 9.0);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cognitive_load.rs
