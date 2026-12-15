// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_7__paradigm_shift.rs bytes=5726 sha256=ea03b367a972ac363b71519f313a642997bc2c9bb1fcb2938027381d93a338b0
//! --- yaml
//! title: paradigm_shift
//! lambda: L071_7
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Kuhn's Paradigm Shifts as Sheaf Replacement
//! substrate: Rust
//! ---
//!
//! # L071_7 — Kuhn's Paradigm Shifts as Sheaf Replacement
//!
//! **Bounty 542:** Normal science is section accumulation within a fixed
//! presheaf; revolution is replacing the entire presheaf when accumulated
//! anomalies form an irreconcilable H¹ class.
//!
//! ## The Obstruction
//!
//! **Incommensurability Obstruction:** Old and new paradigms are not
//! naturally isomorphic — no natural transformation T_old → T_new
//! preserving all sections. The "meaning change" of terms across
//! paradigms is a non-trivial sheaf replacement, not a refinement.

use std::collections::BTreeSet;

// ============================================================================
// Core Types
// ============================================================================

/// A paradigm: a presheaf T over the observation site.
#[derive(Debug, Clone)]
pub struct Paradigm {
    pub name: String,
    pub sections: Vec<String>,  // accumulated normal-science results
    pub anomalies: Vec<String>, // observations that don't glue
}

/// The phase of scientific activity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScientificPhase {
    /// Normal science: section accumulation within T.
    NormalScience,
    /// Crisis: anomalies form a non-trivial H¹ class.
    Crisis,
    /// Revolution: presheaf replacement T → T'.
    Revolution,
}

/// Verdict on paradigm status.
#[derive(Debug, Clone)]
pub struct ParadigmVerdict {
    pub paradigm_name: String,
    pub phase: ScientificPhase,
    pub anomaly_ratio: f64,
    pub h1_nonzero: bool,
}

/// Incommensurability between two paradigms.
#[derive(Debug, Clone)]
pub struct IncommensurabilityVerdict {
    pub old_paradigm: String,
    pub new_paradigm: String,
    pub shared_sections: usize,
    pub lost_sections: usize,
    pub is_incommensurable: bool,
}

// ============================================================================
// Paradigm Dynamics
// ============================================================================

/// Determine the scientific phase of a paradigm.
///
/// Phase = NormalScience if anomaly_ratio < threshold
/// Phase = Crisis if anomaly_ratio ≥ threshold
/// Phase = Revolution if anomalies exceed sections (H¹ dominates H⁰)
pub fn diagnose_phase(paradigm: &Paradigm) -> ParadigmVerdict {
    let total = paradigm.sections.len() + paradigm.anomalies.len();
    let anomaly_ratio = match total {
        0 => 0.0,
        n => paradigm.anomalies.len() as f64 / n as f64,
    };
    let phase = match anomaly_ratio {
        r if r < 0.1 => ScientificPhase::NormalScience,
        r if r < 0.5 => ScientificPhase::Crisis,
        _ => ScientificPhase::Revolution,
    };
    let h1_nonzero = anomaly_ratio >= 0.1;

    ParadigmVerdict {
        paradigm_name: paradigm.name.clone(),
        phase,
        anomaly_ratio,
        h1_nonzero,
    }
}

/// Check incommensurability between old and new paradigms.
///
/// **Theorem:** T_old and T_new are incommensurable iff there exist
/// sections in T_old that have no image under any natural transformation
/// η: T_old → T_new.
pub fn check_incommensurability(old: &Paradigm, new: &Paradigm) -> IncommensurabilityVerdict {
    let old_set: BTreeSet<&str> = old.sections.iter().map(|s| s.as_str()).collect();
    let new_set: BTreeSet<&str> = new.sections.iter().map(|s| s.as_str()).collect();
    let shared = old_set.intersection(&new_set).count();
    let lost = old_set.difference(&new_set).count();

    IncommensurabilityVerdict {
        old_paradigm: old.name.clone(),
        new_paradigm: new.name.clone(),
        shared_sections: shared,
        lost_sections: lost,
        is_incommensurable: lost > 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_normal_science_phase() {
        let p = Paradigm {
            name: "Newtonian".into(),
            sections: (0..100).map(|i| format!("result_{}", i)).collect(),
            anomalies: vec!["mercury".into()],
        };
        let v = diagnose_phase(&p);
        assert_eq!(v.phase, ScientificPhase::NormalScience);
    }

    #[test]
    fn test_crisis_triggers_revolution() {
        let p = Paradigm {
            name: "Ptolemaic".into(),
            sections: vec!["mars".into(), "venus".into()],
            anomalies: vec![
                "retrograde".into(),
                "parallax".into(),
                "epicycle_failure".into(),
            ],
        };
        let v = diagnose_phase(&p);
        assert_eq!(
            v.phase,
            ScientificPhase::Revolution,
            "Anomalies dominate → revolution"
        );
        assert!(v.h1_nonzero, "H¹ ≠ 0: anomalies cannot be glued");
    }

    #[test]
    fn test_incommensurability() {
        let old = Paradigm {
            name: "Phlogiston".into(),
            sections: vec![
                "combustion_releases_phlogiston".into(),
                "calcination".into(),
            ],
            anomalies: vec![],
        };
        let new = Paradigm {
            name: "Oxygen".into(),
            sections: vec!["combustion_binds_oxygen".into(), "calcination".into()],
            anomalies: vec![],
        };
        let v = check_incommensurability(&old, &new);
        assert!(v.is_incommensurable, "Phlogiston → Oxygen: meaning change");
        assert!(v.lost_sections > 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_7__paradigm_shift.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__paradigm_shift.rs bytes=3759 sha256=bd76bd178a12a11a477ee0f99bda61e32384181eea9bfb27f67dea78656b087b

use std::collections::BTreeSet;

#[derive(Debug, Clone)]
pub struct Paradigm {
    pub name: String,
    pub sections: Vec<String>,  // accumulated normal-science results
    pub anomalies: Vec<String>, // observations that don't glue
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScientificPhase {
    NormalScience,
    Crisis,
    Revolution,
}

#[derive(Debug, Clone)]
pub struct ParadigmVerdict {
    pub paradigm_name: String,
    pub phase: ScientificPhase,
    pub anomaly_ratio: f64,
    pub h1_nonzero: bool,
}

#[derive(Debug, Clone)]
pub struct IncommensurabilityVerdict {
    pub old_paradigm: String,
    pub new_paradigm: String,
    pub shared_sections: usize,
    pub lost_sections: usize,
    pub is_incommensurable: bool,
}

pub fn diagnose_phase(paradigm: &Paradigm) -> ParadigmVerdict {
    let total = paradigm.sections.len() + paradigm.anomalies.len();
    let anomaly_ratio = match total {
        0 => 0.0,
        n => paradigm.anomalies.len() as f64 / n as f64,
    };
    let phase = match anomaly_ratio {
        r if r < 0.1 => ScientificPhase::NormalScience,
        r if r < 0.5 => ScientificPhase::Crisis,
        _ => ScientificPhase::Revolution,
    };
    let h1_nonzero = anomaly_ratio >= 0.1;

    ParadigmVerdict {
        paradigm_name: paradigm.name.clone(),
        phase,
        anomaly_ratio,
        h1_nonzero,
    }
}

pub fn check_incommensurability(old: &Paradigm, new: &Paradigm) -> IncommensurabilityVerdict {
    let old_set: BTreeSet<&str> = old.sections.iter().map(|s| s.as_str()).collect();
    let new_set: BTreeSet<&str> = new.sections.iter().map(|s| s.as_str()).collect();
    let shared = old_set.intersection(&new_set).count();
    let lost = old_set.difference(&new_set).count();

    IncommensurabilityVerdict {
        old_paradigm: old.name.clone(),
        new_paradigm: new.name.clone(),
        shared_sections: shared,
        lost_sections: lost,
        is_incommensurable: lost > 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_normal_science_phase() {
        let p = Paradigm {
            name: "Newtonian".into(),
            sections: (0..100).map(|i| format!("result_{}", i)).collect(),
            anomalies: vec!["mercury".into()],
        };
        let v = diagnose_phase(&p);
        assert_eq!(v.phase, ScientificPhase::NormalScience);
    }

    #[test]
    fn test_crisis_triggers_revolution() {
        let p = Paradigm {
            name: "Ptolemaic".into(),
            sections: vec!["mars".into(), "venus".into()],
            anomalies: vec![
                "retrograde".into(),
                "parallax".into(),
                "epicycle_failure".into(),
            ],
        };
        let v = diagnose_phase(&p);
        assert_eq!(
            v.phase,
            ScientificPhase::Revolution,
            "Anomalies dominate → revolution"
        );
        assert!(v.h1_nonzero, "H¹ ≠ 0: anomalies cannot be glued");
    }

    #[test]
    fn test_incommensurability() {
        let old = Paradigm {
            name: "Phlogiston".into(),
            sections: vec![
                "combustion_releases_phlogiston".into(),
                "calcination".into(),
            ],
            anomalies: vec![],
        };
        let new = Paradigm {
            name: "Oxygen".into(),
            sections: vec!["combustion_binds_oxygen".into(), "calcination".into()],
            anomalies: vec![],
        };
        let v = check_incommensurability(&old, &new);
        assert!(v.is_incommensurable, "Phlogiston → Oxygen: meaning change");
        assert!(v.lost_sections > 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__paradigm_shift.rs
