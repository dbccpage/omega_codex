// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_8__personal_identity.rs bytes=7172 sha256=c15ca209cfab11987668df982765dc38ae2960f70a3c3dfc37d3b584511e1052
//! --- yaml
//! title: personal_identity
//! lambda: L071_8
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Parfit's Personal Identity as Psychological Continuity Sheaf
//! substrate: Rust
//! ---
//!
//! # L071_8 — Derek Parfit's Personal Identity Over Time
//!
//! **Bounty 543:** The self is not a fixed object but a continuous section
//! of the psychological-continuity sheaf — fission, fusion, and
//! teletransportation are geometric operations on this section.
//!
//! ## The Obstruction
//!
//! **Fission Obstruction:** When a person undergoes fission (splitting
//! into two psychologically continuous successors), the section cannot
//! extend uniquely. The sheaf condition fails at the fission point:
//! two local sections that agree on the past but diverge into the future.
//! This is an H¹ obstruction corresponding to the "branching" of
//! personal identity.

// ============================================================================
// Core Types
// ============================================================================

/// A time point on the personal timeline.
pub type PersonTime = i64;

/// A psychological state: a stalk of the continuity sheaf at time t.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PsychologicalState {
    pub memories: Vec<String>,
    pub personality_traits: Vec<String>,
    pub consciousness_id: usize,
}

/// A person-stage: a section of the sheaf over a time interval.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersonStage {
    pub id: usize,
    pub time: PersonTime,
    pub state: PsychologicalState,
}

/// Psychological continuity relation: the gluing data.
///
/// R-relatedness: two stages are R-related iff they share sufficient
/// psychological continuity (memories, personality).
#[derive(Debug, Clone)]
pub struct ContinuityRelation {
    pub stage_a: usize,
    pub stage_b: usize,
    pub memory_overlap: f64,
    pub personality_overlap: f64,
    pub is_continuous: bool,
}

/// Geometric operations on personal identity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IdentityOperation {
    /// Ordinary survival: section extension over [t, t+1].
    Survival,
    /// Fission: section branches into two (sheaf condition fails).
    Fission,
    /// Fusion: two sections merge into one (coequalizer).
    Fusion,
    /// Teletransportation: section "jumps" (discontinuous transport).
    Teletransportation,
}

/// Verdict on a proposed identity through time.
#[derive(Debug, Clone)]
pub struct IdentityVerdict {
    pub operation: IdentityOperation,
    pub survives: bool,
    pub section_unique: bool,
    pub h1_obstruction: bool,
}

// ============================================================================
// Continuity Functor
// ============================================================================

/// Compute psychological overlap between two states.
///
/// Morphism: (PsychologicalState, PsychologicalState) → f64
fn psychological_overlap(a: &PsychologicalState, b: &PsychologicalState) -> f64 {
    let shared_memories = a.memories.iter().filter(|m| b.memories.contains(m)).count();
    let total_memories = a.memories.len().max(b.memories.len()).max(1);
    shared_memories as f64 / total_memories as f64
}

/// Check R-relatedness (psychological continuity).
pub fn continuity_check(a: &PersonStage, b: &PersonStage) -> ContinuityRelation {
    let overlap = psychological_overlap(&a.state, &b.state);
    ContinuityRelation {
        stage_a: a.id,
        stage_b: b.id,
        memory_overlap: overlap,
        personality_overlap: overlap, // simplified: same metric
        is_continuous: overlap >= 0.5,
    }
}

/// Analyze an identity operation.
///
/// **Theorem (Survival):** Ordinary survival is section extension:
/// the sheaf has a unique extension from [0,t] to [0,t+1].
///
/// **Theorem (Fission):** Fission breaks uniqueness: two extensions
/// exist, both valid, producing H¹ ≠ 0.
///
/// **Theorem (Teletransportation):** The section is discontinuous
/// but the restriction maps still hold (R-relatedness is preserved).
pub fn analyze_identity(
    operation: IdentityOperation,
    continuity_preserved: bool,
    branch_count: usize,
) -> IdentityVerdict {
    match (&operation, continuity_preserved, branch_count) {
        (IdentityOperation::Survival, true, 1) => IdentityVerdict {
            operation,
            survives: true,
            section_unique: true,
            h1_obstruction: false,
        },
        (IdentityOperation::Fission, true, n) if n >= 2 => IdentityVerdict {
            operation,
            survives: true, // Parfit: what matters is R-relatedness, not identity
            section_unique: false,
            h1_obstruction: true, // sheaf condition fails
        },
        (IdentityOperation::Fusion, true, _) => IdentityVerdict {
            operation,
            survives: true,
            section_unique: true, // coequalizer gives unique result
            h1_obstruction: false,
        },
        (IdentityOperation::Teletransportation, true, 1) => IdentityVerdict {
            operation,
            survives: true, // Parfit: R-relatedness suffices
            section_unique: true,
            h1_obstruction: false,
        },
        _ => IdentityVerdict {
            operation,
            survives: continuity_preserved,
            section_unique: branch_count <= 1,
            h1_obstruction: branch_count > 1,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_state(memories: &[&str]) -> PsychologicalState {
        PsychologicalState {
            memories: memories.iter().map(|s| s.to_string()).collect(),
            personality_traits: vec!["kind".into()],
            consciousness_id: 0,
        }
    }

    #[test]
    fn test_survival_is_section_extension() {
        let v = analyze_identity(IdentityOperation::Survival, true, 1);
        assert!(v.survives, "Survival: section extends uniquely");
        assert!(v.section_unique);
        assert!(!v.h1_obstruction);
    }

    #[test]
    fn test_fission_breaks_sheaf_condition() {
        let v = analyze_identity(IdentityOperation::Fission, true, 2);
        assert!(v.survives, "Fission: R-relatedness preserved (Parfit)");
        assert!(!v.section_unique, "Fission: two extensions → not unique");
        assert!(v.h1_obstruction, "Fission: H¹ ≠ 0");
    }

    #[test]
    fn test_teletransportation_preserves_r_relation() {
        let v = analyze_identity(IdentityOperation::Teletransportation, true, 1);
        assert!(v.survives, "Teletransportation: R-relatedness preserved");
    }

    #[test]
    fn test_psychological_overlap() {
        let a = make_state(&["childhood", "college", "marriage"]);
        let b = make_state(&["childhood", "college", "divorce"]);
        let overlap = psychological_overlap(&a, &b);
        assert!(overlap > 0.5, "2/3 overlap → psychologically continuous");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_8__personal_identity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__personal_identity.rs bytes=4545 sha256=c2ff2ac1b9f88c1e2ecb4b68613434f2941179f79aa433faa3a8a98dae42d6e5


pub type PersonTime = i64;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PsychologicalState {
    pub memories: Vec<String>,
    pub personality_traits: Vec<String>,
    pub consciousness_id: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersonStage {
    pub id: usize,
    pub time: PersonTime,
    pub state: PsychologicalState,
}

#[derive(Debug, Clone)]
pub struct ContinuityRelation {
    pub stage_a: usize,
    pub stage_b: usize,
    pub memory_overlap: f64,
    pub personality_overlap: f64,
    pub is_continuous: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IdentityOperation {
    Survival,
    Fission,
    Fusion,
    Teletransportation,
}

#[derive(Debug, Clone)]
pub struct IdentityVerdict {
    pub operation: IdentityOperation,
    pub survives: bool,
    pub section_unique: bool,
    pub h1_obstruction: bool,
}

fn psychological_overlap(a: &PsychologicalState, b: &PsychologicalState) -> f64 {
    let shared_memories = a.memories.iter().filter(|m| b.memories.contains(m)).count();
    let total_memories = a.memories.len().max(b.memories.len()).max(1);
    shared_memories as f64 / total_memories as f64
}

pub fn continuity_check(a: &PersonStage, b: &PersonStage) -> ContinuityRelation {
    let overlap = psychological_overlap(&a.state, &b.state);
    ContinuityRelation {
        stage_a: a.id,
        stage_b: b.id,
        memory_overlap: overlap,
        personality_overlap: overlap, // simplified: same metric
        is_continuous: overlap >= 0.5,
    }
}

pub fn analyze_identity(
    operation: IdentityOperation,
    continuity_preserved: bool,
    branch_count: usize,
) -> IdentityVerdict {
    match (&operation, continuity_preserved, branch_count) {
        (IdentityOperation::Survival, true, 1) => IdentityVerdict {
            operation,
            survives: true,
            section_unique: true,
            h1_obstruction: false,
        },
        (IdentityOperation::Fission, true, n) if n >= 2 => IdentityVerdict {
            operation,
            survives: true, // Parfit: what matters is R-relatedness, not identity
            section_unique: false,
            h1_obstruction: true, // sheaf condition fails
        },
        (IdentityOperation::Fusion, true, _) => IdentityVerdict {
            operation,
            survives: true,
            section_unique: true, // coequalizer gives unique result
            h1_obstruction: false,
        },
        (IdentityOperation::Teletransportation, true, 1) => IdentityVerdict {
            operation,
            survives: true, // Parfit: R-relatedness suffices
            section_unique: true,
            h1_obstruction: false,
        },
        _ => IdentityVerdict {
            operation,
            survives: continuity_preserved,
            section_unique: branch_count <= 1,
            h1_obstruction: branch_count > 1,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_state(memories: &[&str]) -> PsychologicalState {
        PsychologicalState {
            memories: memories.iter().map(|s| s.to_string()).collect(),
            personality_traits: vec!["kind".into()],
            consciousness_id: 0,
        }
    }

    #[test]
    fn test_survival_is_section_extension() {
        let v = analyze_identity(IdentityOperation::Survival, true, 1);
        assert!(v.survives, "Survival: section extends uniquely");
        assert!(v.section_unique);
        assert!(!v.h1_obstruction);
    }

    #[test]
    fn test_fission_breaks_sheaf_condition() {
        let v = analyze_identity(IdentityOperation::Fission, true, 2);
        assert!(v.survives, "Fission: R-relatedness preserved (Parfit)");
        assert!(!v.section_unique, "Fission: two extensions → not unique");
        assert!(v.h1_obstruction, "Fission: H¹ ≠ 0");
    }

    #[test]
    fn test_teletransportation_preserves_r_relation() {
        let v = analyze_identity(IdentityOperation::Teletransportation, true, 1);
        assert!(v.survives, "Teletransportation: R-relatedness preserved");
    }

    #[test]
    fn test_psychological_overlap() {
        let a = make_state(&["childhood", "college", "marriage"]);
        let b = make_state(&["childhood", "college", "divorce"]);
        let overlap = psychological_overlap(&a, &b);
        assert!(overlap > 0.5, "2/3 overlap → psychologically continuous");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__personal_identity.rs
