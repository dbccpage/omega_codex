// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__incompleteness.rs bytes=6905 sha256=a14f3efd7f254ce3309c045474dd05c032a6d508fe703611162686527f4631c3
//! Incompleteness theorems: Godel I/II, Lob's theorem, GL axioms
//!
//! P-IV-006: Godel's First Incompleteness Theorem
//! P-IV-007: Godel's Second Incompleteness Theorem
//! P-IV-009: Lob's Theorem
//! P-IV-010: Provability Logic GL

/// Godel incompleteness proof structure.
#[derive(Debug, Clone)]
pub struct IncompletenessProof {
    pub theorem_name: &'static str,
    pub hypothesis: &'static str,
    pub key_sentence: &'static str,
    pub proof_steps: Vec<&'static str>,
    pub conclusion: &'static str,
    pub h1_class: u8,
}

/// Derivability condition for Lob / Godel II.
#[derive(Debug, Clone)]
pub struct DerivabilityCondition {
    pub name: &'static str,
    pub formal: &'static str,
    pub informal: &'static str,
}

/// GL modal logic axiom.
#[derive(Debug, Clone)]
pub struct GLAxiom {
    pub name: &'static str,
    pub schema: &'static str,
    pub semantics: &'static str,
}

// ============================================================================
// P-IV-006: Godel's First Incompleteness Theorem
// ============================================================================

pub fn godel_first() -> IncompletenessProof {
    IncompletenessProof {
        theorem_name: "Godel's First Incompleteness Theorem",
        hypothesis: "T is consistent, recursively axiomatizable, extends Robinson Q",
        key_sentence: "G = -Prov_T(<G>) -- 'I am not provable in T'",
        proof_steps: vec![
            "1. By diagonal lemma, exists G: T |- G <-> -Prov_T(<G>).",
            "2. Assume T |- G. Then Prov_T(<G>) holds. By G's definition, T |- -G. Contradiction with consistency.",
            "3. So T |/- G.",
            "4. Assume T |- -G. Then T |- Prov_T(<G>). But since T |/- G, Prov_T(<G>) is false (omega-consistency).",
            "5. By Rosser's improvement: replace omega-consistency with plain consistency using Rosser sentence.",
            "6. Conclude: G is independent of T. T is incomplete. QED",
        ],
        conclusion: "No consistent, sufficiently strong, recursively axiomatizable theory is complete.",
        h1_class: 1,
    }
}

// ============================================================================
// P-IV-007: Godel's Second Incompleteness Theorem
// ============================================================================

pub fn godel_second() -> IncompletenessProof {
    IncompletenessProof {
        theorem_name: "Godel's Second Incompleteness Theorem",
        hypothesis: "T is consistent, recursively axiomatizable, extends PA",
        key_sentence: "Con(T) = -Prov_T(<0=1>)",
        proof_steps: vec![
            "1. The First Incompleteness proof can be formalized within T itself.",
            "2. Specifically, T |- Con(T) -> G (if T is consistent, then G is true).",
            "3. If T |- Con(T), then T |- G. But step 3 of First theorem: T |/- G.",
            "4. So T |/- Con(T). QED",
            "5. This requires the Hilbert-Bernays-Lob derivability conditions (D1, D2, D3).",
        ],
        conclusion: "If T is consistent, T cannot prove its own consistency.",
        h1_class: 1,
    }
}

/// The three HBL derivability conditions.
pub fn derivability_conditions() -> Vec<DerivabilityCondition> {
    vec![
        DerivabilityCondition {
            name: "D1 (Necessitation)",
            formal: "If T |- phi, then T |- Prov_T(<phi>)",
            informal: "Provability is internally representable",
        },
        DerivabilityCondition {
            name: "D2 (Distributivity)",
            formal: "T |- Prov_T(<phi->psi>) -> (Prov_T(<phi>) -> Prov_T(<psi>))",
            informal: "Prov distributes over implication",
        },
        DerivabilityCondition {
            name: "D3 (Formal reflection)",
            formal: "T |- Prov_T(<phi>) -> Prov_T(<Prov_T(<phi>)>)",
            informal: "Provability of provability (positive introspection)",
        },
    ]
}

// ============================================================================
// P-IV-009: Lob's Theorem
// ============================================================================

pub fn lob_theorem() -> IncompletenessProof {
    IncompletenessProof {
        theorem_name: "Lob's Theorem",
        hypothesis: "T extends PA, satisfies D1-D3",
        key_sentence: "If T |- Prov_T(<phi>) -> phi, then T |- phi",
        proof_steps: vec![
            "1. By diagonal lemma, find psi with T |- psi <-> (Prov_T(<psi>) -> phi).",
            "2. Assume T |- Prov_T(<phi>) -> phi.",
            "3. From psi's definition and D1-D3: T |- Prov_T(<psi>) -> Prov_T(<Prov_T(<psi>) -> phi>).",
            "4. By D2: T |- Prov_T(<psi>) -> Prov_T(<phi>).",
            "5. By assumption: T |- Prov_T(<psi>) -> phi.",
            "6. By psi's definition: T |- psi, hence by D1: T |- Prov_T(<psi>), hence T |- phi. QED",
        ],
        conclusion: "Lob generalizes Godel II: take phi = bottom to get 'T |/- Con(T)'.",
        h1_class: 1,
    }
}

// ============================================================================
// P-IV-010: Provability Logic GL
// ============================================================================

pub fn gl_axioms() -> Vec<GLAxiom> {
    vec![
        GLAxiom {
            name: "K",
            schema: "Box(p->q) -> (Box p -> Box q)",
            semantics: "Normal modal logic distribution",
        },
        GLAxiom {
            name: "Lob",
            schema: "Box(Box p -> p) -> Box p",
            semantics: "Lob's theorem as axiom",
        },
        GLAxiom {
            name: "Necessitation",
            schema: "If |- p then |- Box p",
            semantics: "D1 derivability condition",
        },
        GLAxiom {
            name: "Solovay Completeness",
            schema: "GL |- phi iff forall interpretations *: PA |- phi*",
            semantics: "GL is arithmetically sound and complete",
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_godel_first_has_h1() {
        let g = godel_first();
        assert_eq!(g.h1_class, 1, "Godel I is an H1 tear");
        assert!(g.proof_steps.len() >= 5);
    }

    #[test]
    fn test_godel_second_derives_from_first() {
        let g = godel_second();
        assert!(g.proof_steps.iter().any(|s| s.contains("First")));
    }

    #[test]
    fn test_derivability_conditions_three() {
        assert_eq!(derivability_conditions().len(), 3, "D1, D2, D3");
    }

    #[test]
    fn test_lob_generalizes_godel_second() {
        let lob = lob_theorem();
        assert!(lob.conclusion.contains("Godel II"));
    }

    #[test]
    fn test_gl_has_lob_axiom() {
        let axioms = gl_axioms();
        assert!(axioms.iter().any(|a| a.name == "Lob"));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__incompleteness.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__incompleteness.rs bytes=5679 sha256=e09357676fe2961a499772d53e4efb25c3dcc0c1dca6c7ed01e0ff0826366238

#[derive(Debug, Clone)]
pub struct IncompletenessProof {
    pub theorem_name: &'static str,
    pub hypothesis: &'static str,
    pub key_sentence: &'static str,
    pub proof_steps: Vec<&'static str>,
    pub conclusion: &'static str,
    pub h1_class: u8,
}

#[derive(Debug, Clone)]
pub struct DerivabilityCondition {
    pub name: &'static str,
    pub formal: &'static str,
    pub informal: &'static str,
}

#[derive(Debug, Clone)]
pub struct GLAxiom {
    pub name: &'static str,
    pub schema: &'static str,
    pub semantics: &'static str,
}

pub fn godel_first() -> IncompletenessProof {
    IncompletenessProof {
        theorem_name: "Godel's First Incompleteness Theorem",
        hypothesis: "T is consistent, recursively axiomatizable, extends Robinson Q",
        key_sentence: "G = -Prov_T(<G>) -- 'I am not provable in T'",
        proof_steps: vec![
            "1. By diagonal lemma, exists G: T |- G <-> -Prov_T(<G>).",
            "2. Assume T |- G. Then Prov_T(<G>) holds. By G's definition, T |- -G. Contradiction with consistency.",
            "3. So T |/- G.",
            "4. Assume T |- -G. Then T |- Prov_T(<G>). But since T |/- G, Prov_T(<G>) is false (omega-consistency).",
            "5. By Rosser's improvement: replace omega-consistency with plain consistency using Rosser sentence.",
            "6. Conclude: G is independent of T. T is incomplete. QED",
        ],
        conclusion: "No consistent, sufficiently strong, recursively axiomatizable theory is complete.",
        h1_class: 1,
    }
}

pub fn godel_second() -> IncompletenessProof {
    IncompletenessProof {
        theorem_name: "Godel's Second Incompleteness Theorem",
        hypothesis: "T is consistent, recursively axiomatizable, extends PA",
        key_sentence: "Con(T) = -Prov_T(<0=1>)",
        proof_steps: vec![
            "1. The First Incompleteness proof can be formalized within T itself.",
            "2. Specifically, T |- Con(T) -> G (if T is consistent, then G is true).",
            "3. If T |- Con(T), then T |- G. But step 3 of First theorem: T |/- G.",
            "4. So T |/- Con(T). QED",
            "5. This requires the Hilbert-Bernays-Lob derivability conditions (D1, D2, D3).",
        ],
        conclusion: "If T is consistent, T cannot prove its own consistency.",
        h1_class: 1,
    }
}

pub fn derivability_conditions() -> Vec<DerivabilityCondition> {
    vec![
        DerivabilityCondition {
            name: "D1 (Necessitation)",
            formal: "If T |- phi, then T |- Prov_T(<phi>)",
            informal: "Provability is internally representable",
        },
        DerivabilityCondition {
            name: "D2 (Distributivity)",
            formal: "T |- Prov_T(<phi->psi>) -> (Prov_T(<phi>) -> Prov_T(<psi>))",
            informal: "Prov distributes over implication",
        },
        DerivabilityCondition {
            name: "D3 (Formal reflection)",
            formal: "T |- Prov_T(<phi>) -> Prov_T(<Prov_T(<phi>)>)",
            informal: "Provability of provability (positive introspection)",
        },
    ]
}

pub fn lob_theorem() -> IncompletenessProof {
    IncompletenessProof {
        theorem_name: "Lob's Theorem",
        hypothesis: "T extends PA, satisfies D1-D3",
        key_sentence: "If T |- Prov_T(<phi>) -> phi, then T |- phi",
        proof_steps: vec![
            "1. By diagonal lemma, find psi with T |- psi <-> (Prov_T(<psi>) -> phi).",
            "2. Assume T |- Prov_T(<phi>) -> phi.",
            "3. From psi's definition and D1-D3: T |- Prov_T(<psi>) -> Prov_T(<Prov_T(<psi>) -> phi>).",
            "4. By D2: T |- Prov_T(<psi>) -> Prov_T(<phi>).",
            "5. By assumption: T |- Prov_T(<psi>) -> phi.",
            "6. By psi's definition: T |- psi, hence by D1: T |- Prov_T(<psi>), hence T |- phi. QED",
        ],
        conclusion: "Lob generalizes Godel II: take phi = bottom to get 'T |/- Con(T)'.",
        h1_class: 1,
    }
}

pub fn gl_axioms() -> Vec<GLAxiom> {
    vec![
        GLAxiom {
            name: "K",
            schema: "Box(p->q) -> (Box p -> Box q)",
            semantics: "Normal modal logic distribution",
        },
        GLAxiom {
            name: "Lob",
            schema: "Box(Box p -> p) -> Box p",
            semantics: "Lob's theorem as axiom",
        },
        GLAxiom {
            name: "Necessitation",
            schema: "If |- p then |- Box p",
            semantics: "D1 derivability condition",
        },
        GLAxiom {
            name: "Solovay Completeness",
            schema: "GL |- phi iff forall interpretations *: PA |- phi*",
            semantics: "GL is arithmetically sound and complete",
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_godel_first_has_h1() {
        let g = godel_first();
        assert_eq!(g.h1_class, 1, "Godel I is an H1 tear");
        assert!(g.proof_steps.len() >= 5);
    }

    #[test]
    fn test_godel_second_derives_from_first() {
        let g = godel_second();
        assert!(g.proof_steps.iter().any(|s| s.contains("First")));
    }

    #[test]
    fn test_derivability_conditions_three() {
        assert_eq!(derivability_conditions().len(), 3, "D1, D2, D3");
    }

    #[test]
    fn test_lob_generalizes_godel_second() {
        let lob = lob_theorem();
        assert!(lob.conclusion.contains("Godel II"));
    }

    #[test]
    fn test_gl_has_lob_axiom() {
        let axioms = gl_axioms();
        assert!(axioms.iter().any(|a| a.name == "Lob"));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__incompleteness.rs
