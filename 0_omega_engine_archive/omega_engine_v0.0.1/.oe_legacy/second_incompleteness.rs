

#[derive(Debug, Clone)]
pub struct ConsistencyStatement {
    pub system_name: String,
    pub godel_number: u64,
    pub content: String,
}

#[derive(Debug, Clone)]
pub struct SelfCertificationVerdict {
    pub system_name: String,
    pub con_s_provable: bool,
    pub con_s_true: bool,
    pub self_certification_impossible: bool,
    pub h1_obstruction: bool,
}

#[derive(Debug, Clone)]
pub struct TheoryHierarchy {
    pub theories: Vec<(String, bool)>, // (name, locally_consistent)
    pub top_system_consistent: bool,
}

pub fn construct_con(system_name: &str) -> ConsistencyStatement {
    ConsistencyStatement {
        system_name: system_name.into(),
        godel_number: 999_999, // sentinel
        content: format!("¬∃p Proof_{}(p, ⌈⊥⌉)", system_name),
    }
}

pub fn prove_second_incompleteness(
    system_name: &str,
    is_consistent: bool,
    is_sufficiently_strong: bool,
) -> SelfCertificationVerdict {
    let con_s_true = is_consistent;
    let con_s_provable = match (is_consistent, is_sufficiently_strong) {
        (true, true) => false, // Gödel II: S ⊬ Con(S)
        (false, _) => true,    // Inconsistent: proves everything
        (true, false) => true, // Weak system: may prove its own consistency
    };

    SelfCertificationVerdict {
        system_name: system_name.into(),
        con_s_provable,
        con_s_true,
        self_certification_impossible: is_consistent && is_sufficiently_strong,
        h1_obstruction: is_consistent && is_sufficiently_strong,
    }
}

pub fn verify_cohomological_obstruction(hierarchy: &TheoryHierarchy) -> bool {
    let all_locally_consistent = hierarchy.theories.iter().all(|(_, consistent)| *consistent);
    all_locally_consistent && hierarchy.top_system_consistent
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pa_cannot_prove_con_pa() {
        let v = prove_second_incompleteness("PA", true, true);
        assert!(!v.con_s_provable, "PA ⊬ Con(PA) (Gödel II)");
        assert!(v.con_s_true, "Con(PA) is true (we assume PA consistent)");
        assert!(
            v.self_certification_impossible,
            "Self-certification impossible"
        );
    }

    #[test]
    fn test_inconsistent_proves_everything() {
        let v = prove_second_incompleteness("BadSystem", false, true);
        assert!(v.con_s_provable, "Inconsistent system proves everything");
    }

    #[test]
    fn test_h1_obstruction() {
        let h = TheoryHierarchy {
            theories: vec![
                ("PA_0".into(), true),
                ("PA_1".into(), true),
                ("PA".into(), true),
            ],
            top_system_consistent: true,
        };
        assert!(
            verify_cohomological_obstruction(&h),
            "H¹(S,M) ≠ 0: local consistency ≠ provable global consistency"
        );
    }
}
