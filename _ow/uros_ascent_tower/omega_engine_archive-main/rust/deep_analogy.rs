// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l405__deep_analogy.rs bytes=1550 sha256=6d24c4fc54fa34b65208abd21b3d7e2e71fb9302896db97938a231cfe15e1343
//! L405 — Deep Analogy Judge
//!
//! **Operator:** de Rham / Hodge analogy strength between mathematical domains.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AnalogyProfile {
    /// Number of structural correspondences.
    pub correspondences: usize,
    /// Number of structural failures (where the analogy breaks).
    pub failures: usize,
    /// Depth of the analogy (how many levels it extends).
    pub depth: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnalogyVerdict {
    pub strength: f64,
    pub depth: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_analogy(profile: &AnalogyProfile) -> AnalogyVerdict {
    let total = (profile.correspondences + profile.failures).max(1);
    let strength = profile.correspondences as f64 / total as f64;

    let verdict = if strength >= 0.8 && profile.depth >= 3 {
        GovernanceVerdict::Pass
    } else if strength >= 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AnalogyVerdict {
        strength,
        depth: profile.depth,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_deep_analogy() {
        let p = AnalogyProfile {
            correspondences: 9,
            failures: 1,
            depth: 5,
        };
        assert_eq!(judge_analogy(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l405__deep_analogy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__deep_analogy.rs bytes=1256 sha256=9c914f5298077c8327e9c57975720921839506a63e53e6bb4a849720956f5ca3

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AnalogyProfile {
    pub correspondences: usize,
    pub failures: usize,
    pub depth: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnalogyVerdict {
    pub strength: f64,
    pub depth: usize,
    pub verdict: GovernanceVerdict,
}

pub fn judge_analogy(profile: &AnalogyProfile) -> AnalogyVerdict {
    let total = (profile.correspondences + profile.failures).max(1);
    let strength = profile.correspondences as f64 / total as f64;

    let verdict = if strength >= 0.8 && profile.depth >= 3 {
        GovernanceVerdict::Pass
    } else if strength >= 0.5 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AnalogyVerdict {
        strength,
        depth: profile.depth,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_deep_analogy() {
        let p = AnalogyProfile {
            correspondences: 9,
            failures: 1,
            depth: 5,
        };
        assert_eq!(judge_analogy(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__deep_analogy.rs
