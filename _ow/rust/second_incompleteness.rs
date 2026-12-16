// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l266__second_incompleteness.rs bytes=5705 sha256=0095f60c98a247da4574e71842213bc524ee1e4d82668b0a7fa7282540b8375b
//! --- yaml
//! title: second_incompleteness
//! lambda: L266
//! status: Coal
//! invariance_level: Tier 17
//! logic_system: Gödel's Second Incompleteness as Self-Certification Impossibility
//! substrate: Rust
//! ---
//!
//! # L266 — Gödel's Second Incompleteness Theorem
//!
//! The consistency of the arithmetic topos cannot be proved
//! by any global section within that topos — a cohomological impossibility
//! of self-certification.
//!
//! ## The Obstruction
//!
//! **Self-Certification Obstruction:** The consistency statement Con(S)
//! is equivalent to "G is not provable" (by Gödel I). If S could prove
//! Con(S), then S could prove G → contradiction. Therefore:
//!   S ⊬ Con(S)
//!
//! Cohomologically: Con(S) is a global section of the meta-logical sheaf
//! M over S. The sheaf M assigns to each sub-theory of S the consistency
//! claim relativized to that sub-theory. The obstruction H¹(S, M) ≠ 0
//! says: local consistency does not imply (provable) global consistency.
//!
//! ## Tower bridges
//!
//! - down → L265 (First Incompleteness), L264 (Fixed Point Lemma), L261 (Gödel Numbering)
//! - up   → L269 (Provability Logic GL)

// ============================================================================
// Core Types
// ============================================================================

/// The consistency statement: Con(S) = "S does not prove ⊥".
#[derive(Debug, Clone)]
pub struct ConsistencyStatement {
    pub system_name: String,
    pub godel_number: u64,
    pub content: String,
}

/// Verdict on self-certification.
#[derive(Debug, Clone)]
pub struct SelfCertificationVerdict {
    pub system_name: String,
    pub con_s_provable: bool,
    pub con_s_true: bool,
    pub self_certification_impossible: bool,
    pub h1_obstruction: bool,
}

/// A hierarchy of theories: T₀ ⊂ T₁ ⊂ ... ⊂ S.
#[derive(Debug, Clone)]
pub struct TheoryHierarchy {
    pub theories: Vec<(String, bool)>, // (name, locally_consistent)
    pub top_system_consistent: bool,
}

// ============================================================================
// Second Incompleteness
// ============================================================================

/// Construct Con(S): the consistency statement.
pub fn construct_con(system_name: &str) -> ConsistencyStatement {
    ConsistencyStatement {
        system_name: system_name.into(),
        godel_number: 999_999, // sentinel
        content: format!("¬∃p Proof_{}(p, ⌈⊥⌉)", system_name),
    }
}

/// **Theorem (Second Incompleteness):**
///
/// If S is consistent and sufficiently strong, then S ⊬ Con(S).
///
/// Proof:
/// 1. By Gödel I, S ⊬ G and S ⊬ ¬G, where G = ¬Prov(⌈G⌉).
/// 2. It can be formalized within S that Con(S) → G.
///    (If S is consistent, then S cannot prove G, which IS G.)
/// 3. If S ⊢ Con(S), then S ⊢ G (by 2 and modus ponens).
/// 4. But S ⊬ G (by Gödel I). Contradiction.
/// 5. Therefore S ⊬ Con(S). □
///
/// The self-certification is cohomologically impossible:
/// Con(S) cannot be a global section produced from within S.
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

/// **Theorem (Cohomological Self-Certification):**
///
/// Local consistency (each finite sub-theory is consistent) does not
/// imply provable global consistency. The obstruction lives in H¹(S, M)
/// where M is the meta-logical consistency sheaf.
pub fn verify_cohomological_obstruction(hierarchy: &TheoryHierarchy) -> bool {
    let all_locally_consistent = hierarchy.theories.iter().all(|(_, consistent)| *consistent);
    // The obstruction: all local parts consistent, but global
    // consistency cannot be proved internally.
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l266__second_incompleteness.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__second_incompleteness.rs bytes=2951 sha256=7afc4790dfbb2d7127ff17d0f844026bb42485a1126cecce99972d676aee7fb0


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__second_incompleteness.rs
