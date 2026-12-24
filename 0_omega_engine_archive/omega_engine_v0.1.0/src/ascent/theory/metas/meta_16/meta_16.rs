//! --- yaml
//! title: Meta 16
//! file_name: meta_16.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-16: Conformal (Koroviev) — TQFT Cobordism Anomaly Detector
//!
//! FSP question: "Is the cobordism anomaly-free?"

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::ascent::{AscentLevel, FspView};

/// Cobordism record: partition function values + central charge.
#[derive(Debug, Clone)]
pub struct CobordismRecord {
    pub dimension: usize,
    pub partition_values: Vec<f64>,
    pub central_charge: f64,
    pub euler_characteristic: i32,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum AnomalyClassification {
    AnomalyFree,
    ConformalAnomaly {
        central_charge: f64,
    },
    GravitationalAnomaly {
        partition_spread: f64,
    },
    MixedAnomaly {
        central_charge: f64,
        partition_spread: f64,
    },
    Indeterminate,
}

const ANOMALY_TOL: f64 = 1e-8;

impl CobordismRecord {
    pub fn partition_spread(&self) -> f64 {
        if self.partition_values.is_empty() {
            return 0.0;
        }
        let max = self
            .partition_values
            .iter()
            .cloned()
            .fold(f64::NEG_INFINITY, f64::max);
        let min = self
            .partition_values
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min);
        max - min
    }

    pub fn classify(&self) -> AnomalyClassification {
        if self.partition_values.is_empty() {
            return AnomalyClassification::Indeterminate;
        }
        let c_ok = self.central_charge.abs() < ANOMALY_TOL;
        let z_ok = self.partition_spread() < ANOMALY_TOL;
        match (c_ok, z_ok) {
            (true, true) => AnomalyClassification::AnomalyFree,
            (false, true) => AnomalyClassification::ConformalAnomaly {
                central_charge: self.central_charge,
            },
            (true, false) => AnomalyClassification::GravitationalAnomaly {
                partition_spread: self.partition_spread(),
            },
            (false, false) => AnomalyClassification::MixedAnomaly {
                central_charge: self.central_charge,
                partition_spread: self.partition_spread(),
            },
        }
    }

    pub fn to_verdict(&self) -> OmegaVerdict {
        match self.classify() {
            AnomalyClassification::AnomalyFree => OmegaVerdict::Diamond,
            AnomalyClassification::ConformalAnomaly { .. } => OmegaVerdict::Goo,
            AnomalyClassification::GravitationalAnomaly { .. }
            | AnomalyClassification::MixedAnomaly { .. } => OmegaVerdict::Coal,
            AnomalyClassification::Indeterminate => OmegaVerdict::Void,
        }
    }
}

pub struct Meta16;

impl AscentLevel for Meta16 {
    type Object = CobordismRecord;
    fn character() -> &'static str {
        "Koroviev"
    }
    fn level() -> u8 {
        16
    }
}

impl Meta16 {
    pub fn lift(dim: usize, pvs: Vec<f64>, c: f64, chi: i32) -> CobordismRecord {
        CobordismRecord {
            dimension: dim,
            partition_values: pvs,
            central_charge: c,
            euler_characteristic: chi,
        }
    }
    pub fn forget(r: &CobordismRecord) -> AnomalyClassification {
        r.classify()
    }
    pub fn fsp_reduction(r: &CobordismRecord) -> FspView {
        FspView {
            level: 16,
            character: "Koroviev",
            description: format!(
                "c={:.4}, spread={:.2e}, {:?}",
                r.central_charge,
                r.partition_spread(),
                r.classify()
            ),
            classification: None,
            problem: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_anomaly_free() {
        let r = CobordismRecord {
            dimension: 2,
            partition_values: vec![1.0, 1.0],
            central_charge: 0.0,
            euler_characteristic: 2,
        };
        assert!(matches!(r.classify(), AnomalyClassification::AnomalyFree));
        assert_eq!(r.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_conformal_anomaly() {
        let r = CobordismRecord {
            dimension: 2,
            partition_values: vec![1.0, 1.0],
            central_charge: 26.0,
            euler_characteristic: 2,
        };
        assert!(matches!(
            r.classify(),
            AnomalyClassification::ConformalAnomaly { .. }
        ));
        assert_eq!(r.to_verdict(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_gravitational_anomaly() {
        let r = CobordismRecord {
            dimension: 3,
            partition_values: vec![1.0, 1.5, 0.8],
            central_charge: 0.0,
            euler_characteristic: 0,
        };
        assert!(matches!(
            r.classify(),
            AnomalyClassification::GravitationalAnomaly { .. }
        ));
        assert_eq!(r.to_verdict(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_indeterminate() {
        let r = CobordismRecord {
            dimension: 2,
            partition_values: vec![],
            central_charge: 0.0,
            euler_characteristic: 0,
        };
        assert_eq!(r.to_verdict(), OmegaVerdict::Void);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta16::character(), "Koroviev");
        assert_eq!(Meta16::level(), 16);
    }
}
