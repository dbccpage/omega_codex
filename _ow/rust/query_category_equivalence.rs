// --- begin source: omega_engine_v0.1.0__omega_core__src__auto_p_db__query_category_equivalence.rs bytes=25218 sha256=1715cee0959a39999da375237661b23da4b826d4f4e3af7a09efc9d83a293d5b
//! --- yaml
//! title: query_category_equivalence
//! file_name: query_category_equivalence.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/query_category_equivalence.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: Topos Quantum Theory (Omega)
//! substrate: Rust
//! description: >
//!   Rust master for the Query Category Q. Objects are typed relational algebra
//!   expressions, morphisms are semantics-preserving rewrite rules. The central
//!   theorem: two queries are equivalent iff there exists an isomorphism in Q.
//!   The H1 obstruction measures rewrite rule incompleteness -- when H1 > 0
//!   the optimizer has blind spots that no rewrite chain can bridge.
//!   Python forge: query_category_equivalence.py
//! content_hash: 7f2cc9fa05dbebe70b05bd8a148535dd16b1ce73ee3f23a9d3fb78a5605a8cfc
//! version: 1
//! ---

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: QueryCategoryEquivalence,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

// ---------------------------------------------------------------------------
// 1. Rewrite Rule Identifiers -- named morphisms of Q
// ---------------------------------------------------------------------------

/// Named rewrite rules drawn from relational algebra identities.
/// Each rule is a morphism f: q -> q' in Q preserving evaluation semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RewriteRuleId {
    /// sigma_a(sigma_b(R)) <-> sigma_b(sigma_a(R))
    SelectCommute,
    /// sigma_{a AND b}(R) <-> sigma_a(sigma_b(R))
    SelectConjunction,
    /// sigma_p(R join S) -> sigma_p(R) join S  (when p references only R)
    SelectPushdownJoin,
    /// R join_p S <-> S join_p R
    JoinCommute,
    /// (R join S) join T <-> R join (S join T)
    JoinAssociate,
    /// pi_A(sigma_p(R)) -> sigma_p(pi_{A union cols(p)}(R))
    ProjectPushdown,
    /// pi_A(pi_B(R)) -> pi_{A intersect B}(R)
    ProjectCollapse,
    /// R union S <-> S union R
    UnionCommute,
    /// (R union S) union T <-> R union (S union T)
    UnionAssociate,
    /// q -> q (null rewrite / identity morphism)
    Identity,
}

impl RewriteRuleId {
    /// Whether this rule is a self-inverse (involution).
    pub fn is_involution(self) -> bool {
        matches!(
            self,
            RewriteRuleId::SelectCommute
                | RewriteRuleId::SelectConjunction
                | RewriteRuleId::JoinCommute
                | RewriteRuleId::UnionCommute
                | RewriteRuleId::Identity
        )
    }
}

// ---------------------------------------------------------------------------
// 2. Query Node Kinds -- structural classification of AST nodes
// ---------------------------------------------------------------------------

/// The kinds of nodes in the query AST (objects of Q).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QueryNodeKind {
    BaseRelation,
    Select,
    Project,
    Join,
    Union,
    Difference,
    Rename,
}

// ---------------------------------------------------------------------------
// 3. Isomorphism Witness Structure
// ---------------------------------------------------------------------------

/// A single rewrite step: a morphism in Q.
#[derive(Clone, Debug, PartialEq)]
pub struct RewriteStep {
    pub rule: RewriteRuleId,
    pub source_label: String,
    pub target_label: String,
}

/// A composed morphism in Q: a sequence of rewrite steps.
#[derive(Clone, Debug, PartialEq)]
pub struct RewriteChain {
    pub steps: Vec<RewriteStep>,
}

impl RewriteChain {
    pub fn identity(label: &str) -> Self {
        Self {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::Identity,
                source_label: label.to_string(),
                target_label: label.to_string(),
            }],
        }
    }

    pub fn length(&self) -> usize {
        self.steps.len()
    }

    pub fn source_label(&self) -> &str {
        assert!(
            !self.steps.is_empty(),
            "RewriteChain must have at least one step."
        );
        &self.steps[0].source_label
    }

    pub fn target_label(&self) -> &str {
        assert!(
            !self.steps.is_empty(),
            "RewriteChain must have at least one step."
        );
        &self.steps[self.steps.len() - 1].target_label
    }

    /// Whether all steps are identity rewrites.
    pub fn is_identity(&self) -> bool {
        self.steps.iter().all(|s| s.rule == RewriteRuleId::Identity)
    }
}

/// A witness that two queries are isomorphic in Q.
///
/// forward:  f: q1 -> q2
/// backward: g: q2 -> q1
/// such that g.f = id_{q1} and f.g = id_{q2}.
#[derive(Clone, Debug)]
pub struct IsomorphismWitness {
    pub forward: RewriteChain,
    pub backward: RewriteChain,
}

impl IsomorphismWitness {
    /// Verify the witness: forward.source == backward.target AND
    /// forward.target == backward.source.
    pub fn is_valid(&self) -> bool {
        self.forward.source_label() == self.backward.target_label()
            && self.forward.target_label() == self.backward.source_label()
    }
}

// ---------------------------------------------------------------------------
// 4. H1 Obstruction Computation
// ---------------------------------------------------------------------------

/// An equivalence triple: two query labels and an optional isomorphism witness.
pub struct EquivalenceTriple {
    pub q1_label: String,
    pub q2_label: String,
    pub witness: Option<IsomorphismWitness>,
}

/// Result of computing H1 obstruction over a set of equivalence triples.
#[derive(Clone, Debug)]
pub struct H1ObstructionResult {
    pub h1_value: usize,
    pub total_pairs: usize,
    pub witnessed_count: usize,
    pub unwitnessed_count: usize,
    pub completeness_ratio: f64,
    pub is_complete: bool,
}

/// Compute the H1 obstruction from a set of equivalence triples.
///
/// H1 = 0 means the rewrite rule set is COMPLETE: every semantic equivalence
/// has a syntactic witness.  H1 > 0 means INCOMPLETE: the optimizer has blind spots.
pub fn compute_h1_obstruction(triples: &[EquivalenceTriple]) -> H1ObstructionResult {
    let total_pairs = triples.len();
    let unwitnessed_count = triples
        .iter()
        .filter(|t| match &t.witness {
            None => true,
            Some(w) => !w.is_valid(),
        })
        .count();
    let witnessed_count = total_pairs - unwitnessed_count;
    let completeness_ratio = if total_pairs > 0 {
        witnessed_count as f64 / total_pairs as f64
    } else {
        1.0
    };

    H1ObstructionResult {
        h1_value: unwitnessed_count,
        total_pairs,
        witnessed_count,
        unwitnessed_count,
        completeness_ratio,
        is_complete: unwitnessed_count == 0,
    }
}

// ---------------------------------------------------------------------------
// 5. PyO3 Verdict Struct and Evaluation
// ---------------------------------------------------------------------------

/// The verdict of evaluating the Query Category Q.
#[pyclass]
#[derive(Clone, Debug)]
pub struct QueryCategoryVerdict {
    /// Number of query pairs tested for isomorphism.
    #[pyo3(get)]
    pub total_pairs_tested: usize,

    /// Number of pairs where an isomorphism was found.
    #[pyo3(get)]
    pub witnessed_count: usize,

    /// Number of pairs that are semantically equivalent but unwitnessed.
    #[pyo3(get)]
    pub unwitnessed_count: usize,

    /// H1 obstruction value (0 = complete, >0 = incomplete rule set).
    #[pyo3(get)]
    pub h1_obstruction: usize,

    /// Completeness ratio: witnessed / total (1.0 = perfect).
    #[pyo3(get)]
    pub completeness_ratio: f64,

    /// Whether the rewrite rule set is complete (H1 == 0).
    #[pyo3(get)]
    pub is_complete: bool,

    /// H1 tear magnitude for consistency with other engine verdicts.
    #[pyo3(get)]
    pub h1_tear: f64,

    /// Whether selection commutativity was witnessed.
    #[pyo3(get)]
    pub select_commute_witnessed: bool,

    /// Whether join commutativity was witnessed.
    #[pyo3(get)]
    pub join_commute_witnessed: bool,

    /// Whether non-equivalent queries were correctly rejected.
    #[pyo3(get)]
    pub non_equivalent_rejected: bool,
}

#[pymethods]
impl QueryCategoryVerdict {
    #[new]
    #[allow(clippy::too_many_arguments)]
    fn new(
        total_pairs_tested: usize,
        witnessed_count: usize,
        unwitnessed_count: usize,
        h1_obstruction: usize,
        completeness_ratio: f64,
        is_complete: bool,
        h1_tear: f64,
        select_commute_witnessed: bool,
        join_commute_witnessed: bool,
        non_equivalent_rejected: bool,
    ) -> Self {
        Self {
            total_pairs_tested,
            witnessed_count,
            unwitnessed_count,
            h1_obstruction,
            completeness_ratio,
            is_complete,
            h1_tear,
            select_commute_witnessed,
            join_commute_witnessed,
            non_equivalent_rejected,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "QueryCategoryVerdict(pairs={}, witnessed={}, h1={}, complete={}, h1_tear={:.4})",
            self.total_pairs_tested,
            self.witnessed_count,
            self.h1_obstruction,
            self.is_complete,
            self.h1_tear,
        )
    }
}

/// Parse a rewrite rule name to a RewriteRuleId.
///
/// Returns None if the name is unrecognized.
fn parse_rule(name: &str) -> Option<RewriteRuleId> {
    match name {
        "SelectCommute" => Some(RewriteRuleId::SelectCommute),
        "SelectConjunction" => Some(RewriteRuleId::SelectConjunction),
        "SelectPushdownJoin" => Some(RewriteRuleId::SelectPushdownJoin),
        "JoinCommute" => Some(RewriteRuleId::JoinCommute),
        "JoinAssociate" => Some(RewriteRuleId::JoinAssociate),
        "ProjectPushdown" => Some(RewriteRuleId::ProjectPushdown),
        "ProjectCollapse" => Some(RewriteRuleId::ProjectCollapse),
        "UnionCommute" => Some(RewriteRuleId::UnionCommute),
        "UnionAssociate" => Some(RewriteRuleId::UnionAssociate),
        "Identity" => Some(RewriteRuleId::Identity),
        _ => None,
    }
}

/// Build a rewrite chain from source/target labels and rule name list.
fn build_chain(
    source_label: &str,
    target_label: &str,
    rule_names: &[String],
) -> Option<RewriteChain> {
    if rule_names.is_empty() {
        return Some(RewriteChain::identity(source_label));
    }

    let mut steps: Vec<RewriteStep> = Vec::with_capacity(rule_names.len());
    for (i, name) in rule_names.iter().enumerate() {
        let rule = parse_rule(name)?;
        let src = if i == 0 {
            source_label.to_string()
        } else {
            format!("{}__step_{}", source_label, i)
        };
        let tgt = if i == rule_names.len() - 1 {
            target_label.to_string()
        } else {
            format!("{}__step_{}", source_label, i + 1)
        };
        steps.push(RewriteStep {
            rule,
            source_label: src,
            target_label: tgt,
        });
    }

    Some(RewriteChain { steps })
}

/// Evaluate the Query Category Q using the canonical test suite from the Python forge.
///
/// This runs the same four tests as `QueryCategoryEngine.evaluate()`:
/// 1. Selection commutativity (isomorphism should exist)
/// 2. Join commutativity (isomorphism should exist)
/// 3. Non-equivalent queries (no isomorphism should exist)
/// 4. H1 obstruction (unwitnessed semantic equivalence)
///
/// Returns a QueryCategoryVerdict summarizing all results.
#[pyfunction]
pub fn evaluate_query_category() -> QueryCategoryVerdict {
    // --- Test 1: Selection commutativity ---
    // q1 = sigma_{salary>50000}(sigma_{dept_id=3}(emp))
    // q2 = sigma_{dept_id=3}(sigma_{salary>50000}(emp))
    // Forward: SelectCommute, Backward: SelectCommute (involution)
    let fwd_1 = build_chain(
        "sigma[salary>50000](sigma[dept_id=3](emp))",
        "sigma[dept_id=3](sigma[salary>50000](emp))",
        &["SelectCommute".to_string()],
    );
    let bwd_1 = build_chain(
        "sigma[dept_id=3](sigma[salary>50000](emp))",
        "sigma[salary>50000](sigma[dept_id=3](emp))",
        &["SelectCommute".to_string()],
    );

    let iso_1 = match (fwd_1, bwd_1) {
        (Some(f), Some(b)) => {
            let w = IsomorphismWitness {
                forward: f,
                backward: b,
            };
            if w.is_valid() {
                Some(w)
            } else {
                None
            }
        }
        _ => None,
    };

    // --- Test 2: Join commutativity ---
    // q3 = emp join dept, q4 = dept join emp
    let fwd_2 = build_chain(
        "emp_join_dept",
        "dept_join_emp",
        &["JoinCommute".to_string()],
    );
    let bwd_2 = build_chain(
        "dept_join_emp",
        "emp_join_dept",
        &["JoinCommute".to_string()],
    );

    let iso_2 = match (fwd_2, bwd_2) {
        (Some(f), Some(b)) => {
            let w = IsomorphismWitness {
                forward: f,
                backward: b,
            };
            if w.is_valid() {
                Some(w)
            } else {
                None
            }
        }
        _ => None,
    };

    // --- Test 3: Non-equivalent queries (should NOT produce isomorphism) ---
    // q5 = sigma_{salary>50000}(emp), q6 = sigma_{salary<50000}(emp)
    // Identity rewrite on q5 does not land on q6 unless q5 == q6 structurally
    let fwd_3 = build_chain(
        "sigma[salary>50000](emp)",
        "sigma[salary>50000](emp)", // Identity maps to self, not to q6
        &["Identity".to_string()],
    );
    let bwd_3 = build_chain(
        "sigma[salary<50000](emp)",
        "sigma[salary<50000](emp)",
        &["Identity".to_string()],
    );

    // This witness must FAIL is_valid because forward.target != backward.source
    let iso_3 = match (fwd_3, bwd_3) {
        (Some(f), Some(b)) => {
            let w = IsomorphismWitness {
                forward: f,
                backward: b,
            };
            if w.is_valid() {
                Some(w)
            } else {
                None
            }
        }
        _ => None,
    };
    let non_equivalent_rejected = iso_3.is_none();

    // --- Test 4: H1 obstruction ---
    // Unwitnessed pair: project-select reordering (no rule chain connects them)
    let triples = vec![
        EquivalenceTriple {
            q1_label: "sigma[salary>50000](sigma[dept_id=3](emp))".to_string(),
            q2_label: "sigma[dept_id=3](sigma[salary>50000](emp))".to_string(),
            witness: iso_1.clone(),
        },
        EquivalenceTriple {
            q1_label: "emp_join_dept".to_string(),
            q2_label: "dept_join_emp".to_string(),
            witness: iso_2.clone(),
        },
        EquivalenceTriple {
            q1_label: "pi[emp_id,name](sigma[dept_id=3](emp))".to_string(),
            q2_label: "sigma[dept_id=3](pi[emp_id,name,dept_id](emp))".to_string(),
            witness: None, // UNWITNESSED: project-select reorder
        },
    ];

    let h1 = compute_h1_obstruction(&triples);

    let select_commute_witnessed = iso_1.is_some();
    let join_commute_witnessed = iso_2.is_some();

    QueryCategoryVerdict::new(
        h1.total_pairs,
        h1.witnessed_count,
        h1.unwitnessed_count,
        h1.h1_value,
        h1.completeness_ratio,
        h1.is_complete,
        h1.h1_value as f64,
        select_commute_witnessed,
        join_commute_witnessed,
        non_equivalent_rejected,
    )
}

/// Evaluate a custom set of equivalence pairs for H1 obstruction.
///
/// # Arguments
/// * `q1_labels` - Labels for the first query in each pair.
/// * `q2_labels` - Labels for the second query in each pair.
/// * `forward_rules` - Comma-separated rule names for the forward chain (empty = unwitnessed).
/// * `backward_rules` - Comma-separated rule names for the backward chain (empty = unwitnessed).
///
/// Returns a QueryCategoryVerdict.
#[pyfunction]
pub fn evaluate_query_category_custom(
    q1_labels: Vec<String>,
    q2_labels: Vec<String>,
    forward_rules: Vec<String>,
    backward_rules: Vec<String>,
) -> QueryCategoryVerdict {
    assert_eq!(
        q1_labels.len(),
        q2_labels.len(),
        "q1_labels and q2_labels must have equal length."
    );
    assert_eq!(
        q1_labels.len(),
        forward_rules.len(),
        "Labels and forward_rules must have equal length."
    );
    assert_eq!(
        q1_labels.len(),
        backward_rules.len(),
        "Labels and backward_rules must have equal length."
    );

    let mut triples: Vec<EquivalenceTriple> = Vec::new();

    for i in 0..q1_labels.len() {
        let witness = if forward_rules[i].is_empty() || backward_rules[i].is_empty() {
            None
        } else {
            let fwd_names: Vec<String> = forward_rules[i]
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            let bwd_names: Vec<String> = backward_rules[i]
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();

            let fwd = build_chain(&q1_labels[i], &q2_labels[i], &fwd_names);
            let bwd = build_chain(&q2_labels[i], &q1_labels[i], &bwd_names);

            match (fwd, bwd) {
                (Some(f), Some(b)) => {
                    let w = IsomorphismWitness {
                        forward: f,
                        backward: b,
                    };
                    if w.is_valid() {
                        Some(w)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };

        triples.push(EquivalenceTriple {
            q1_label: q1_labels[i].clone(),
            q2_label: q2_labels[i].clone(),
            witness,
        });
    }

    let h1 = compute_h1_obstruction(&triples);

    QueryCategoryVerdict::new(
        h1.total_pairs,
        h1.witnessed_count,
        h1.unwitnessed_count,
        h1.h1_value,
        h1.completeness_ratio,
        h1.is_complete,
        h1.h1_value as f64,
        false, // custom evaluation does not distinguish specific tests
        false,
        false,
    )
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rewrite_rule_involution() {
        assert!(RewriteRuleId::SelectCommute.is_involution());
        assert!(RewriteRuleId::JoinCommute.is_involution());
        assert!(RewriteRuleId::Identity.is_involution());
        assert!(!RewriteRuleId::JoinAssociate.is_involution());
        assert!(!RewriteRuleId::SelectPushdownJoin.is_involution());
    }

    #[test]
    fn test_parse_rule() {
        assert_eq!(
            parse_rule("SelectCommute"),
            Some(RewriteRuleId::SelectCommute)
        );
        assert_eq!(parse_rule("Identity"), Some(RewriteRuleId::Identity));
        assert_eq!(parse_rule("NonExistent"), None);
    }

    #[test]
    fn test_rewrite_chain_identity() {
        let chain = RewriteChain::identity("q1");
        assert!(chain.is_identity());
        assert_eq!(chain.length(), 1);
        assert_eq!(chain.source_label(), "q1");
        assert_eq!(chain.target_label(), "q1");
    }

    #[test]
    fn test_isomorphism_witness_valid() {
        let fwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::SelectCommute,
                source_label: "q1".to_string(),
                target_label: "q2".to_string(),
            }],
        };
        let bwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::SelectCommute,
                source_label: "q2".to_string(),
                target_label: "q1".to_string(),
            }],
        };
        let witness = IsomorphismWitness {
            forward: fwd,
            backward: bwd,
        };
        assert!(witness.is_valid());
    }

    #[test]
    fn test_isomorphism_witness_invalid_mismatch() {
        let fwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::Identity,
                source_label: "q1".to_string(),
                target_label: "q1".to_string(),
            }],
        };
        let bwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::Identity,
                source_label: "q2".to_string(),
                target_label: "q2".to_string(),
            }],
        };
        let witness = IsomorphismWitness {
            forward: fwd,
            backward: bwd,
        };
        assert!(!witness.is_valid());
    }

    #[test]
    fn test_h1_all_witnessed() {
        let triples = vec![EquivalenceTriple {
            q1_label: "a".to_string(),
            q2_label: "b".to_string(),
            witness: Some(IsomorphismWitness {
                forward: build_chain("a", "b", &["SelectCommute".to_string()]).unwrap(),
                backward: build_chain("b", "a", &["SelectCommute".to_string()]).unwrap(),
            }),
        }];
        let result = compute_h1_obstruction(&triples);
        assert_eq!(result.h1_value, 0);
        assert!(result.is_complete);
        assert!((result.completeness_ratio - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_h1_with_gap() {
        let triples = vec![
            EquivalenceTriple {
                q1_label: "a".to_string(),
                q2_label: "b".to_string(),
                witness: Some(IsomorphismWitness {
                    forward: build_chain("a", "b", &["JoinCommute".to_string()]).unwrap(),
                    backward: build_chain("b", "a", &["JoinCommute".to_string()]).unwrap(),
                }),
            },
            EquivalenceTriple {
                q1_label: "c".to_string(),
                q2_label: "d".to_string(),
                witness: None,
            },
        ];
        let result = compute_h1_obstruction(&triples);
        assert_eq!(result.h1_value, 1);
        assert!(!result.is_complete);
        assert_eq!(result.witnessed_count, 1);
        assert_eq!(result.unwitnessed_count, 1);
    }

    #[test]
    fn test_evaluate_query_category_canonical() {
        let verdict = evaluate_query_category();

        assert!(verdict.select_commute_witnessed);
        assert!(verdict.join_commute_witnessed);
        assert!(verdict.non_equivalent_rejected);

        assert_eq!(verdict.h1_obstruction, 1);
        assert!(!verdict.is_complete);

        assert_eq!(verdict.total_pairs_tested, 3);
        assert_eq!(verdict.witnessed_count, 2);
        assert_eq!(verdict.unwitnessed_count, 1);

        let expected_ratio = 2.0 / 3.0;
        assert!(
            (verdict.completeness_ratio - expected_ratio).abs() < 1e-4,
            "Expected completeness ratio ~{:.4}, got {:.4}",
            expected_ratio,
            verdict.completeness_ratio
        );

        assert!((verdict.h1_tear - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_build_chain_empty_rules() {
        let chain = build_chain("q1", "q2", &[]);
        assert!(chain.is_some());
        let c = chain.unwrap();
        assert!(c.is_identity());
        assert_eq!(c.source_label(), "q1");
    }

    #[test]
    fn test_build_chain_invalid_rule() {
        let chain = build_chain("q1", "q2", &["FakeRule".to_string()]);
        assert!(chain.is_none());
    }

    #[test]
    fn test_build_chain_multi_step() {
        let chain = build_chain(
            "q1",
            "q3",
            &["SelectCommute".to_string(), "JoinCommute".to_string()],
        );
        assert!(chain.is_some());
        let c = chain.unwrap();
        assert_eq!(c.length(), 2);
        assert_eq!(c.source_label(), "q1");
        assert_eq!(c.target_label(), "q3");
        assert!(!c.is_identity());
    }

    #[test]
    fn test_empty_triples_complete() {
        let result = compute_h1_obstruction(&[]);
        assert_eq!(result.h1_value, 0);
        assert!(result.is_complete);
        assert!((result.completeness_ratio - 1.0).abs() < 1e-12);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__auto_p_db__query_category_equivalence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__database__query_category_equivalence.rs bytes=18982 sha256=3c6c6b4fde871a9cb4c93fe79a79d83532e40eaa95d6e6d455c5c28464082ca1

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: QueryCategoryEquivalence,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RewriteRuleId {
    SelectCommute,
    SelectConjunction,
    SelectPushdownJoin,
    JoinCommute,
    JoinAssociate,
    ProjectPushdown,
    ProjectCollapse,
    UnionCommute,
    UnionAssociate,
    Identity,
}

impl RewriteRuleId {
    pub fn is_involution(self) -> bool {
        matches!(
            self,
            RewriteRuleId::SelectCommute
                | RewriteRuleId::SelectConjunction
                | RewriteRuleId::JoinCommute
                | RewriteRuleId::UnionCommute
                | RewriteRuleId::Identity
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QueryNodeKind {
    BaseRelation,
    Select,
    Project,
    Join,
    Union,
    Difference,
    Rename,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RewriteStep {
    pub rule: RewriteRuleId,
    pub source_label: String,
    pub target_label: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RewriteChain {
    pub steps: Vec<RewriteStep>,
}

impl RewriteChain {
    pub fn identity(label: &str) -> Self {
        Self {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::Identity,
                source_label: label.to_string(),
                target_label: label.to_string(),
            }],
        }
    }

    pub fn length(&self) -> usize {
        self.steps.len()
    }

    pub fn source_label(&self) -> &str {
        assert!(
            !self.steps.is_empty(),
            "RewriteChain must have at least one step."
        );
        &self.steps[0].source_label
    }

    pub fn target_label(&self) -> &str {
        assert!(
            !self.steps.is_empty(),
            "RewriteChain must have at least one step."
        );
        &self.steps[self.steps.len() - 1].target_label
    }

    pub fn is_identity(&self) -> bool {
        self.steps.iter().all(|s| s.rule == RewriteRuleId::Identity)
    }
}

#[derive(Clone, Debug)]
pub struct IsomorphismWitness {
    pub forward: RewriteChain,
    pub backward: RewriteChain,
}

impl IsomorphismWitness {
    pub fn is_valid(&self) -> bool {
        self.forward.source_label() == self.backward.target_label()
            && self.forward.target_label() == self.backward.source_label()
    }
}

pub struct EquivalenceTriple {
    pub q1_label: String,
    pub q2_label: String,
    pub witness: Option<IsomorphismWitness>,
}

#[derive(Clone, Debug)]
pub struct H1ObstructionResult {
    pub h1_value: usize,
    pub total_pairs: usize,
    pub witnessed_count: usize,
    pub unwitnessed_count: usize,
    pub completeness_ratio: f64,
    pub is_complete: bool,
}

pub fn compute_h1_obstruction(triples: &[EquivalenceTriple]) -> H1ObstructionResult {
    let total_pairs = triples.len();
    let unwitnessed_count = triples
        .iter()
        .filter(|t| match &t.witness {
            None => true,
            Some(w) => !w.is_valid(),
        })
        .count();
    let witnessed_count = total_pairs - unwitnessed_count;
    let completeness_ratio = if total_pairs > 0 {
        witnessed_count as f64 / total_pairs as f64
    } else {
        1.0
    };

    H1ObstructionResult {
        h1_value: unwitnessed_count,
        total_pairs,
        witnessed_count,
        unwitnessed_count,
        completeness_ratio,
        is_complete: unwitnessed_count == 0,
    }
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct QueryCategoryVerdict {
    #[pyo3(get)]
    pub total_pairs_tested: usize,

    #[pyo3(get)]
    pub witnessed_count: usize,

    #[pyo3(get)]
    pub unwitnessed_count: usize,

    #[pyo3(get)]
    pub h1_obstruction: usize,

    #[pyo3(get)]
    pub completeness_ratio: f64,

    #[pyo3(get)]
    pub is_complete: bool,

    #[pyo3(get)]
    pub h1_tear: f64,

    #[pyo3(get)]
    pub select_commute_witnessed: bool,

    #[pyo3(get)]
    pub join_commute_witnessed: bool,

    #[pyo3(get)]
    pub non_equivalent_rejected: bool,
}

#[pymethods]
impl QueryCategoryVerdict {
    #[new]
    #[allow(clippy::too_many_arguments)]
    fn new(
        total_pairs_tested: usize,
        witnessed_count: usize,
        unwitnessed_count: usize,
        h1_obstruction: usize,
        completeness_ratio: f64,
        is_complete: bool,
        h1_tear: f64,
        select_commute_witnessed: bool,
        join_commute_witnessed: bool,
        non_equivalent_rejected: bool,
    ) -> Self {
        Self {
            total_pairs_tested,
            witnessed_count,
            unwitnessed_count,
            h1_obstruction,
            completeness_ratio,
            is_complete,
            h1_tear,
            select_commute_witnessed,
            join_commute_witnessed,
            non_equivalent_rejected,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "QueryCategoryVerdict(pairs={}, witnessed={}, h1={}, complete={}, h1_tear={:.4})",
            self.total_pairs_tested,
            self.witnessed_count,
            self.h1_obstruction,
            self.is_complete,
            self.h1_tear,
        )
    }
}

fn parse_rule(name: &str) -> Option<RewriteRuleId> {
    match name {
        "SelectCommute" => Some(RewriteRuleId::SelectCommute),
        "SelectConjunction" => Some(RewriteRuleId::SelectConjunction),
        "SelectPushdownJoin" => Some(RewriteRuleId::SelectPushdownJoin),
        "JoinCommute" => Some(RewriteRuleId::JoinCommute),
        "JoinAssociate" => Some(RewriteRuleId::JoinAssociate),
        "ProjectPushdown" => Some(RewriteRuleId::ProjectPushdown),
        "ProjectCollapse" => Some(RewriteRuleId::ProjectCollapse),
        "UnionCommute" => Some(RewriteRuleId::UnionCommute),
        "UnionAssociate" => Some(RewriteRuleId::UnionAssociate),
        "Identity" => Some(RewriteRuleId::Identity),
        _ => None,
    }
}

fn build_chain(
    source_label: &str,
    target_label: &str,
    rule_names: &[String],
) -> Option<RewriteChain> {
    if rule_names.is_empty() {
        return Some(RewriteChain::identity(source_label));
    }

    let mut steps: Vec<RewriteStep> = Vec::with_capacity(rule_names.len());
    for (i, name) in rule_names.iter().enumerate() {
        let rule = parse_rule(name)?;
        let src = if i == 0 {
            source_label.to_string()
        } else {
            format!("{}__step_{}", source_label, i)
        };
        let tgt = if i == rule_names.len() - 1 {
            target_label.to_string()
        } else {
            format!("{}__step_{}", source_label, i + 1)
        };
        steps.push(RewriteStep {
            rule,
            source_label: src,
            target_label: tgt,
        });
    }

    Some(RewriteChain { steps })
}

#[pyfunction]
pub fn evaluate_query_category() -> QueryCategoryVerdict {
    let fwd_1 = build_chain(
        "sigma[salary>50000](sigma[dept_id=3](emp))",
        "sigma[dept_id=3](sigma[salary>50000](emp))",
        &["SelectCommute".to_string()],
    );
    let bwd_1 = build_chain(
        "sigma[dept_id=3](sigma[salary>50000](emp))",
        "sigma[salary>50000](sigma[dept_id=3](emp))",
        &["SelectCommute".to_string()],
    );

    let iso_1 = match (fwd_1, bwd_1) {
        (Some(f), Some(b)) => {
            let w = IsomorphismWitness {
                forward: f,
                backward: b,
            };
            if w.is_valid() {
                Some(w)
            } else {
                None
            }
        }
        _ => None,
    };

    let fwd_2 = build_chain(
        "emp_join_dept",
        "dept_join_emp",
        &["JoinCommute".to_string()],
    );
    let bwd_2 = build_chain(
        "dept_join_emp",
        "emp_join_dept",
        &["JoinCommute".to_string()],
    );

    let iso_2 = match (fwd_2, bwd_2) {
        (Some(f), Some(b)) => {
            let w = IsomorphismWitness {
                forward: f,
                backward: b,
            };
            if w.is_valid() {
                Some(w)
            } else {
                None
            }
        }
        _ => None,
    };

    let fwd_3 = build_chain(
        "sigma[salary>50000](emp)",
        "sigma[salary>50000](emp)", // Identity maps to self, not to q6
        &["Identity".to_string()],
    );
    let bwd_3 = build_chain(
        "sigma[salary<50000](emp)",
        "sigma[salary<50000](emp)",
        &["Identity".to_string()],
    );

    let iso_3 = match (fwd_3, bwd_3) {
        (Some(f), Some(b)) => {
            let w = IsomorphismWitness {
                forward: f,
                backward: b,
            };
            if w.is_valid() {
                Some(w)
            } else {
                None
            }
        }
        _ => None,
    };
    let non_equivalent_rejected = iso_3.is_none();

    let triples = vec![
        EquivalenceTriple {
            q1_label: "sigma[salary>50000](sigma[dept_id=3](emp))".to_string(),
            q2_label: "sigma[dept_id=3](sigma[salary>50000](emp))".to_string(),
            witness: iso_1.clone(),
        },
        EquivalenceTriple {
            q1_label: "emp_join_dept".to_string(),
            q2_label: "dept_join_emp".to_string(),
            witness: iso_2.clone(),
        },
        EquivalenceTriple {
            q1_label: "pi[emp_id,name](sigma[dept_id=3](emp))".to_string(),
            q2_label: "sigma[dept_id=3](pi[emp_id,name,dept_id](emp))".to_string(),
            witness: None, // UNWITNESSED: project-select reorder
        },
    ];

    let h1 = compute_h1_obstruction(&triples);

    let select_commute_witnessed = iso_1.is_some();
    let join_commute_witnessed = iso_2.is_some();

    QueryCategoryVerdict::new(
        h1.total_pairs,
        h1.witnessed_count,
        h1.unwitnessed_count,
        h1.h1_value,
        h1.completeness_ratio,
        h1.is_complete,
        h1.h1_value as f64,
        select_commute_witnessed,
        join_commute_witnessed,
        non_equivalent_rejected,
    )
}

#[pyfunction]
pub fn evaluate_query_category_custom(
    q1_labels: Vec<String>,
    q2_labels: Vec<String>,
    forward_rules: Vec<String>,
    backward_rules: Vec<String>,
) -> QueryCategoryVerdict {
    assert_eq!(
        q1_labels.len(),
        q2_labels.len(),
        "q1_labels and q2_labels must have equal length."
    );
    assert_eq!(
        q1_labels.len(),
        forward_rules.len(),
        "Labels and forward_rules must have equal length."
    );
    assert_eq!(
        q1_labels.len(),
        backward_rules.len(),
        "Labels and backward_rules must have equal length."
    );

    let mut triples: Vec<EquivalenceTriple> = Vec::new();

    for i in 0..q1_labels.len() {
        let witness = if forward_rules[i].is_empty() || backward_rules[i].is_empty() {
            None
        } else {
            let fwd_names: Vec<String> = forward_rules[i]
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            let bwd_names: Vec<String> = backward_rules[i]
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();

            let fwd = build_chain(&q1_labels[i], &q2_labels[i], &fwd_names);
            let bwd = build_chain(&q2_labels[i], &q1_labels[i], &bwd_names);

            match (fwd, bwd) {
                (Some(f), Some(b)) => {
                    let w = IsomorphismWitness {
                        forward: f,
                        backward: b,
                    };
                    if w.is_valid() {
                        Some(w)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };

        triples.push(EquivalenceTriple {
            q1_label: q1_labels[i].clone(),
            q2_label: q2_labels[i].clone(),
            witness,
        });
    }

    let h1 = compute_h1_obstruction(&triples);

    QueryCategoryVerdict::new(
        h1.total_pairs,
        h1.witnessed_count,
        h1.unwitnessed_count,
        h1.h1_value,
        h1.completeness_ratio,
        h1.is_complete,
        h1.h1_value as f64,
        false, // custom evaluation does not distinguish specific tests
        false,
        false,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rewrite_rule_involution() {
        assert!(RewriteRuleId::SelectCommute.is_involution());
        assert!(RewriteRuleId::JoinCommute.is_involution());
        assert!(RewriteRuleId::Identity.is_involution());
        assert!(!RewriteRuleId::JoinAssociate.is_involution());
        assert!(!RewriteRuleId::SelectPushdownJoin.is_involution());
    }

    #[test]
    fn test_parse_rule() {
        assert_eq!(
            parse_rule("SelectCommute"),
            Some(RewriteRuleId::SelectCommute)
        );
        assert_eq!(parse_rule("Identity"), Some(RewriteRuleId::Identity));
        assert_eq!(parse_rule("NonExistent"), None);
    }

    #[test]
    fn test_rewrite_chain_identity() {
        let chain = RewriteChain::identity("q1");
        assert!(chain.is_identity());
        assert_eq!(chain.length(), 1);
        assert_eq!(chain.source_label(), "q1");
        assert_eq!(chain.target_label(), "q1");
    }

    #[test]
    fn test_isomorphism_witness_valid() {
        let fwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::SelectCommute,
                source_label: "q1".to_string(),
                target_label: "q2".to_string(),
            }],
        };
        let bwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::SelectCommute,
                source_label: "q2".to_string(),
                target_label: "q1".to_string(),
            }],
        };
        let witness = IsomorphismWitness {
            forward: fwd,
            backward: bwd,
        };
        assert!(witness.is_valid());
    }

    #[test]
    fn test_isomorphism_witness_invalid_mismatch() {
        let fwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::Identity,
                source_label: "q1".to_string(),
                target_label: "q1".to_string(),
            }],
        };
        let bwd = RewriteChain {
            steps: vec![RewriteStep {
                rule: RewriteRuleId::Identity,
                source_label: "q2".to_string(),
                target_label: "q2".to_string(),
            }],
        };
        let witness = IsomorphismWitness {
            forward: fwd,
            backward: bwd,
        };
        assert!(!witness.is_valid());
    }

    #[test]
    fn test_h1_all_witnessed() {
        let triples = vec![EquivalenceTriple {
            q1_label: "a".to_string(),
            q2_label: "b".to_string(),
            witness: Some(IsomorphismWitness {
                forward: build_chain("a", "b", &["SelectCommute".to_string()]).unwrap(),
                backward: build_chain("b", "a", &["SelectCommute".to_string()]).unwrap(),
            }),
        }];
        let result = compute_h1_obstruction(&triples);
        assert_eq!(result.h1_value, 0);
        assert!(result.is_complete);
        assert!((result.completeness_ratio - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_h1_with_gap() {
        let triples = vec![
            EquivalenceTriple {
                q1_label: "a".to_string(),
                q2_label: "b".to_string(),
                witness: Some(IsomorphismWitness {
                    forward: build_chain("a", "b", &["JoinCommute".to_string()]).unwrap(),
                    backward: build_chain("b", "a", &["JoinCommute".to_string()]).unwrap(),
                }),
            },
            EquivalenceTriple {
                q1_label: "c".to_string(),
                q2_label: "d".to_string(),
                witness: None,
            },
        ];
        let result = compute_h1_obstruction(&triples);
        assert_eq!(result.h1_value, 1);
        assert!(!result.is_complete);
        assert_eq!(result.witnessed_count, 1);
        assert_eq!(result.unwitnessed_count, 1);
    }

    #[test]
    fn test_evaluate_query_category_canonical() {
        let verdict = evaluate_query_category();

        assert!(verdict.select_commute_witnessed);
        assert!(verdict.join_commute_witnessed);
        assert!(verdict.non_equivalent_rejected);

        assert_eq!(verdict.h1_obstruction, 1);
        assert!(!verdict.is_complete);

        assert_eq!(verdict.total_pairs_tested, 3);
        assert_eq!(verdict.witnessed_count, 2);
        assert_eq!(verdict.unwitnessed_count, 1);

        let expected_ratio = 2.0 / 3.0;
        assert!(
            (verdict.completeness_ratio - expected_ratio).abs() < 1e-4,
            "Expected completeness ratio ~{:.4}, got {:.4}",
            expected_ratio,
            verdict.completeness_ratio
        );

        assert!((verdict.h1_tear - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_build_chain_empty_rules() {
        let chain = build_chain("q1", "q2", &[]);
        assert!(chain.is_some());
        let c = chain.unwrap();
        assert!(c.is_identity());
        assert_eq!(c.source_label(), "q1");
    }

    #[test]
    fn test_build_chain_invalid_rule() {
        let chain = build_chain("q1", "q2", &["FakeRule".to_string()]);
        assert!(chain.is_none());
    }

    #[test]
    fn test_build_chain_multi_step() {
        let chain = build_chain(
            "q1",
            "q3",
            &["SelectCommute".to_string(), "JoinCommute".to_string()],
        );
        assert!(chain.is_some());
        let c = chain.unwrap();
        assert_eq!(c.length(), 2);
        assert_eq!(c.source_label(), "q1");
        assert_eq!(c.target_label(), "q3");
        assert!(!c.is_identity());
    }

    #[test]
    fn test_empty_triples_complete() {
        let result = compute_h1_obstruction(&[]);
        assert_eq!(result.h1_value, 0);
        assert!(result.is_complete);
        assert!((result.completeness_ratio - 1.0).abs() < 1e-12);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__database__query_category_equivalence.rs
