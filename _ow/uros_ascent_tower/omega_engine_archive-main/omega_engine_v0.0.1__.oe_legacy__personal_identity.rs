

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
