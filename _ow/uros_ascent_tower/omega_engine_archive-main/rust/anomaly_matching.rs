// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l413__anomaly_matching.rs bytes=2156 sha256=58e86300751f03a80194d0194f24067baf0e6007477555c69377cd2ff29f83c3
//! L413 — Anomaly Matching Judge
//!
//! **Operator:** 't Hooft anomaly matching between UV and IR descriptions.
//!
//! If a symmetry has an anomaly in the UV, the same anomaly must appear in
//! the IR. This constrains the IR dynamics.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AnomalyProfile {
    /// Anomaly coefficients in UV theory.
    pub uv_anomalies: Vec<f64>,
    /// Anomaly coefficients in IR theory.
    pub ir_anomalies: Vec<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnomalyVerdict {
    pub max_mismatch: f64,
    pub matches: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_anomaly_matching(profile: &AnomalyProfile) -> AnomalyVerdict {
    let n = profile.uv_anomalies.len().min(profile.ir_anomalies.len());
    if n == 0 {
        return AnomalyVerdict {
            max_mismatch: 0.0,
            matches: true,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut max_mm = 0.0f64;
    for i in 0..n {
        let mm = (profile.uv_anomalies[i] - profile.ir_anomalies[i]).abs();
        max_mm = max_mm.max(mm);
    }

    let matches = max_mm < 1e-6;

    let verdict = if matches {
        GovernanceVerdict::Pass
    } else if max_mm < 0.1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AnomalyVerdict {
        max_mismatch: max_mm,
        matches,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_matched() {
        let p = AnomalyProfile {
            uv_anomalies: vec![1.0, 2.0, 3.0],
            ir_anomalies: vec![1.0, 2.0, 3.0],
        };
        assert_eq!(judge_anomaly_matching(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mismatched() {
        let p = AnomalyProfile {
            uv_anomalies: vec![1.0, 2.0],
            ir_anomalies: vec![1.0, 5.0],
        };
        assert_eq!(judge_anomaly_matching(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l413__anomaly_matching.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__anomaly_matching.rs bytes=1821 sha256=a38b445b3b60b5a936dd6be18ad4f329c68efa786233106540636a98be13c35e

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AnomalyProfile {
    pub uv_anomalies: Vec<f64>,
    pub ir_anomalies: Vec<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnomalyVerdict {
    pub max_mismatch: f64,
    pub matches: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_anomaly_matching(profile: &AnomalyProfile) -> AnomalyVerdict {
    let n = profile.uv_anomalies.len().min(profile.ir_anomalies.len());
    if n == 0 {
        return AnomalyVerdict {
            max_mismatch: 0.0,
            matches: true,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut max_mm = 0.0f64;
    for i in 0..n {
        let mm = (profile.uv_anomalies[i] - profile.ir_anomalies[i]).abs();
        max_mm = max_mm.max(mm);
    }

    let matches = max_mm < 1e-6;

    let verdict = if matches {
        GovernanceVerdict::Pass
    } else if max_mm < 0.1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AnomalyVerdict {
        max_mismatch: max_mm,
        matches,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_matched() {
        let p = AnomalyProfile {
            uv_anomalies: vec![1.0, 2.0, 3.0],
            ir_anomalies: vec![1.0, 2.0, 3.0],
        };
        assert_eq!(judge_anomaly_matching(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_mismatched() {
        let p = AnomalyProfile {
            uv_anomalies: vec![1.0, 2.0],
            ir_anomalies: vec![1.0, 5.0],
        };
        assert_eq!(judge_anomaly_matching(&p).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__anomaly_matching.rs
