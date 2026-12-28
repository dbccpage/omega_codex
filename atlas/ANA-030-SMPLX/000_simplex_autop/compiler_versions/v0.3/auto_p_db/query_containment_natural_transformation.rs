//! --- yaml
//! title: query_containment_natural_transformation
//! file_name: query_containment_natural_transformation.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/query_containment_natural_transformation.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Computer Science -- The Absolute Optimizer Core
//! substrate: Rust
//! description: >
//!   Lambda 622: Query Containment via Natural Transformation -- Rust master.
//!   Implements the Chandra-Merlin theorem (1977): for conjunctive queries Q1, Q2,
//!   the containment Q1 subseteq Q2 holds on every database instance iff there
//!   exists a homomorphism h: body(Q2) -> body(Q1) mapping head(Q2) to head(Q1).
//!   Categorically, h is a natural transformation eta: Q2 => Q1 between the
//!   pattern functors.  The canonical database D_{Q2} (frozen body of Q2) is the
//!   universal test instance.
//!   Python forge: query_containment_natural_transformation.py
//! content_hash: e03cbdb50c8c0c0442b9a796642398389d889f7b954b4ab04d3ea82e8bbf22bf
//! version: 2
//! ---

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: QueryContainmentNaturalTransformation,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use std::collections::{BTreeMap, BTreeSet};

// ---------------------------------------------------------------------------
// 1. Terms -- The Atomic Elements
// ---------------------------------------------------------------------------

/// A term in a conjunctive query is either a universally-quantified variable
/// or a ground constant (fixed domain element).
#[pyclass]
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TermKind {
    Variable,
    Constant,
}

/// An atomic term: a named variable or a ground constant.
///
/// Domain: TermKind
/// Codomain: String (the identifier or value)
/// Law: Variables are universally quantified; constants are fixed domain elements.
#[pyclass]
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Term {
    #[pyo3(get)]
    pub kind: TermKind,
    #[pyo3(get)]
    pub name: String,
}

#[pymethods]
impl Term {
    #[new]
    fn new(kind: TermKind, name: String) -> Self {
        Self { kind, name }
    }

    /// Construct a variable term.
    #[staticmethod]
    fn var(name: &str) -> Self {
        Self {
            kind: TermKind::Variable,
            name: name.to_string(),
        }
    }

    /// Construct a constant term.
    #[staticmethod]
    fn constant(value: &str) -> Self {
        Self {
            kind: TermKind::Constant,
            name: value.to_string(),
        }
    }

    /// Whether this term is a variable.
    fn is_variable(&self) -> bool {
        self.kind == TermKind::Variable
    }

    fn __repr__(&self) -> String {
        match self.kind {
            TermKind::Variable => format!("?{}", self.name),
            TermKind::Constant => format!("'{}'", self.name),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Relational Atoms -- Objects of the Pattern Category P_Q
// ---------------------------------------------------------------------------

/// A relational atom R(t_1, ..., t_n): one object of the pattern category.
///
/// An atom is an assertion that a tuple of terms belongs to a named relation.
/// In the categorical reading: each atom is an object in P_Q, and the functor
/// Q maps it to a relation schema in the data category D.
#[pyclass]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RelAtom {
    #[pyo3(get)]
    pub relation: String,
    #[pyo3(get)]
    pub terms: Vec<Term>,
}

#[pymethods]
impl RelAtom {
    #[new]
    fn new(relation: String, terms: Vec<Term>) -> Self {
        Self { relation, terms }
    }

    /// All variable names appearing in this atom.
    fn variables(&self) -> BTreeSet<String> {
        self.terms
            .iter()
            .filter(|t| t.is_variable())
            .map(|t| t.name.clone())
            .collect()
    }

    fn __repr__(&self) -> String {
        let args: Vec<String> = self.terms.iter().map(|t| t.__repr__()).collect();
        format!("{}({})", self.relation, args.join(", "))
    }
}

// ---------------------------------------------------------------------------
// 3. Conjunctive Query -- Functor from P_Q to D
// ---------------------------------------------------------------------------

/// A conjunctive query Q = SELECT head_terms FROM body_atoms.
///
/// Categorically: Q is a functor from the pattern category P_Q (whose objects
/// are the body atoms and whose morphisms are shared-variable bindings) to the
/// data category D.  The head_terms define the output: the image of the functor
/// on the terminal object.
///
/// Safety condition: every head variable must appear in at least one body atom.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ConjunctiveQuery {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub head_terms: Vec<Term>,
    #[pyo3(get)]
    pub body: Vec<RelAtom>,
}

#[pymethods]
impl ConjunctiveQuery {
    #[new]
    fn new(name: String, head_terms: Vec<Term>, body: Vec<RelAtom>) -> PyResult<Self> {
        if body.is_empty() {
            return Err(pyo3::exceptions::PyValueError::new_err(format!(
                "Query '{}' must have at least one body atom. \
                 An empty body produces the trivial query (no pattern category).",
                name
            )));
        }
        let body_vars = all_body_variables_inner(&body);
        for t in &head_terms {
            if t.is_variable() && !body_vars.contains(&t.name) {
                return Err(pyo3::exceptions::PyValueError::new_err(format!(
                    "Query '{}': head variable ?{} does not appear in any body atom. \
                     Violates the safety condition.",
                    name, t.name
                )));
            }
        }
        Ok(Self {
            name,
            head_terms,
            body,
        })
    }

    fn __repr__(&self) -> String {
        let head: Vec<String> = self.head_terms.iter().map(|t| t.__repr__()).collect();
        let body_strs: Vec<String> = self.body.iter().map(|a| a.__repr__()).collect();
        format!(
            "{}({}) :- {}",
            self.name,
            head.join(", "),
            body_strs.join(" AND ")
        )
    }
}

/// Collect all variable names from the body atoms (internal helper).
fn all_body_variables_inner(body: &[RelAtom]) -> BTreeSet<String> {
    let mut vars = BTreeSet::new();
    for atom in body {
        for t in &atom.terms {
            if t.is_variable() {
                vars.insert(t.name.clone());
            }
        }
    }
    vars
}

/// Collect head variable names from a query.
#[allow(dead_code)]
fn head_variable_names(q: &ConjunctiveQuery) -> BTreeSet<String> {
    q.head_terms
        .iter()
        .filter(|t| t.is_variable())
        .map(|t| t.name.clone())
        .collect()
}

// ---------------------------------------------------------------------------
// 4. Homomorphism -- Natural Transformation eta: Q2 => Q1
// ---------------------------------------------------------------------------

/// A homomorphism h: body(Q_source) -> body(Q_target).
///
/// Maps each variable in Q_source to a term in Q_target such that:
/// 1. Every body atom of Q_source, under h, becomes a body atom of Q_target.
/// 2. The head mapping is consistent: h(head(Q_source)) = head(Q_target).
///
/// Categorically: h is a natural transformation from functor Q_source to
/// functor Q_target.  The naturality condition is exactly the requirement
/// that h maps atoms to atoms (preserving relational structure at each
/// component).
///
/// By Chandra-Merlin: existence of h implies Q_target subseteq Q_source.
/// (Note the direction reversal.)
#[pyclass]
#[derive(Clone, Debug)]
pub struct Homomorphism {
    #[pyo3(get)]
    pub source_query: String,
    #[pyo3(get)]
    pub target_query: String,
    /// Mapping from variable names (in Q_source) to terms (in Q_target).
    pub mapping: BTreeMap<String, Term>,
}

#[pymethods]
impl Homomorphism {
    #[new]
    fn new(source_query: String, target_query: String, mapping: BTreeMap<String, Term>) -> Self {
        Self {
            source_query,
            target_query,
            mapping,
        }
    }

    /// Human-readable mapping description.
    fn mapping_str(&self) -> String {
        let pairs: Vec<String> = self
            .mapping
            .iter()
            .map(|(k, v)| format!("?{} -> {}", k, v.__repr__()))
            .collect();
        pairs.join(", ")
    }

    fn __repr__(&self) -> String {
        format!(
            "Homomorphism({} -> {}: {})",
            self.source_query,
            self.target_query,
            self.mapping_str()
        )
    }
}

impl Homomorphism {
    /// Apply the homomorphism to a single term.
    #[allow(dead_code)]
    fn apply_to_term(&self, term: &Term) -> Term {
        if term.is_variable() {
            self.mapping
                .get(&term.name)
                .cloned()
                .unwrap_or_else(|| term.clone())
        } else {
            // Constants are fixed points of every homomorphism
            term.clone()
        }
    }

    /// Apply the homomorphism to an atom (component of the natural transformation).
    #[allow(dead_code)]
    fn apply_to_atom(&self, atom: &RelAtom) -> RelAtom {
        let mapped_terms: Vec<Term> = atom.terms.iter().map(|t| self.apply_to_term(t)).collect();
        RelAtom {
            relation: atom.relation.clone(),
            terms: mapped_terms,
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Homomorphism Search -- Backtracking with Pruning
// ---------------------------------------------------------------------------

/// Try to extend the partial mapping so that source_atom maps to target_atom.
///
/// Returns the extended mapping, or None if no consistent extension exists.
/// This is one component of the naturality condition: the square for this
/// atom must commute.
fn atom_matches(
    source_atom: &RelAtom,
    target_atom: &RelAtom,
    partial: &BTreeMap<String, Term>,
) -> Option<BTreeMap<String, Term>> {
    if source_atom.relation != target_atom.relation {
        return None;
    }
    if source_atom.terms.len() != target_atom.terms.len() {
        return None;
    }

    let mut extended = partial.clone();
    for (s_term, t_term) in source_atom.terms.iter().zip(target_atom.terms.iter()) {
        if s_term.is_variable() {
            if let Some(existing) = extended.get(&s_term.name) {
                if existing != t_term {
                    return None; // Conflict -- naturality violated
                }
            } else {
                extended.insert(s_term.name.clone(), t_term.clone());
            }
        } else {
            // Source is a constant: target must be the same constant
            if t_term != s_term {
                return None;
            }
        }
    }
    Some(extended)
}

/// Backtracking search for a homomorphism mapping all source atoms into the
/// target atom set.
///
/// This is the NP-hard core of the Chandra-Merlin procedure.  For small
/// queries (the typical case in optimization), the search terminates quickly.
fn search_homomorphism(
    source_atoms: &[RelAtom],
    target_atoms: &[RelAtom],
    atom_index: usize,
    partial: &BTreeMap<String, Term>,
    source_head: &[Term],
    target_head: &[Term],
) -> Option<BTreeMap<String, Term>> {
    if atom_index >= source_atoms.len() {
        // All source atoms mapped successfully
        // Verify head consistency
        if source_head.len() != target_head.len() {
            return None;
        }
        for (s_head, t_head) in source_head.iter().zip(target_head.iter()) {
            if s_head.is_variable() {
                let mapped = partial.get(&s_head.name).unwrap_or(s_head);
                if mapped != t_head {
                    return None; // Invalid head mapping, backtrack and try another homomorphism!
                }
            } else if s_head != t_head {
                return None;
            }
        }
        return Some(partial.clone());
    }

    let src = &source_atoms[atom_index];
    for tgt in target_atoms {
        if let Some(extended) = atom_matches(src, tgt, partial) {
            let result = search_homomorphism(
                source_atoms,
                target_atoms,
                atom_index + 1,
                &extended,
                source_head,
                target_head,
            );
            if result.is_some() {
                return result;
            }
        }
    }
    None
}

/// Find a homomorphism h: body(q_source) -> body(q_target), if one exists.
///
/// By Chandra-Merlin: if h exists AND maps head(q_source) to head(q_target),
/// then q_target subseteq q_source.
///
/// Returns the Homomorphism (natural transformation), or None if containment
/// does not hold.
pub fn find_homomorphism(
    q_source: &ConjunctiveQuery,
    q_target: &ConjunctiveQuery,
) -> Option<Homomorphism> {
    let mapping = search_homomorphism(
        &q_source.body,
        &q_target.body,
        0,
        &BTreeMap::new(),
        &q_source.head_terms,
        &q_target.head_terms,
    )?;

    Some(Homomorphism {
        source_query: q_source.name.clone(),
        target_query: q_target.name.clone(),
        mapping,
    })
}

// ---------------------------------------------------------------------------
// 6. Canonical Database -- The Universal Witness
// ---------------------------------------------------------------------------

/// The frozen body of a conjunctive query Q.
///
/// D_Q is the canonical database: create one tuple per body atom, using
/// variables as distinct domain values.
///
/// Key property: Q(D_Q) is non-empty (the identity substitution witnesses it).
/// By Chandra-Merlin: Q1 subseteq Q2 iff Q2(D_{Q1}) returns the frozen head of Q1.
/// If containment fails, D_{Q1} is the counterexample.
#[pyclass]
#[derive(Clone, Debug)]
pub struct CanonicalDatabase {
    #[pyo3(get)]
    pub source_query_name: String,
    /// Each tuple: (relation_name, (value_1, ..., value_n))
    pub tuples: Vec<(String, Vec<String>)>,
}

#[pymethods]
impl CanonicalDatabase {
    #[new]
    fn new(source_query_name: String) -> Self {
        Self {
            source_query_name,
            tuples: Vec::new(),
        }
    }

    fn __repr__(&self) -> String {
        let tups: Vec<String> = self
            .tuples
            .iter()
            .map(|(rel, vals)| format!("{}({})", rel, vals.join(", ")))
            .collect();
        format!(
            "CanonicalDB({}: [{}])",
            self.source_query_name,
            tups.join("; ")
        )
    }
}

/// Build the canonical database from a query's body atoms.
///
/// Each variable becomes a distinct constant named after itself.
/// Each constant remains as-is.
pub fn build_canonical_database(q: &ConjunctiveQuery) -> CanonicalDatabase {
    let mut tuples = Vec::new();
    for atom in &q.body {
        let values: Vec<String> = atom.terms.iter().map(|t| t.name.clone()).collect();
        tuples.push((atom.relation.clone(), values));
    }
    CanonicalDatabase {
        source_query_name: q.name.clone(),
        tuples,
    }
}

/// Evaluate whether the given query returns the expected frozen head tuple on the
/// canonical database.
///
/// Searches for a substitution theta mapping query variables to canonical
/// constants such that every body atom under theta appears in the canonical
/// database, AND the query's head under theta matches expected_head.
pub fn evaluate_query_on_canonical(
    query: &ConjunctiveQuery,
    canon: &CanonicalDatabase,
    expected_head: &[Term],
) -> bool {
    // Build target atoms: treat canonical tuples as all-constant RelAtoms
    let target_atoms: Vec<RelAtom> = canon
        .tuples
        .iter()
        .map(|(rel, vals)| {
            let terms: Vec<Term> = vals.iter().map(|v| Term::constant(v)).collect();
            RelAtom {
                relation: rel.clone(),
                terms,
            }
        })
        .collect();

    // Since canon is a frozen database, the expected_head is also frozen (i.e. constants)
    let frozen_head: Vec<Term> = expected_head
        .iter()
        .map(|t| Term::constant(&t.name))
        .collect();

    let mapping = search_homomorphism(
        &query.body,
        &target_atoms,
        0,
        &BTreeMap::new(),
        &query.head_terms,
        &frozen_head,
    );
    mapping.is_some()
}

// ---------------------------------------------------------------------------
// 7. Verdicts -- PyO3 Result Structs
// ---------------------------------------------------------------------------

/// The result of a single containment check Q1 subseteq Q2.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ContainmentVerdict {
    #[pyo3(get)]
    pub query_1_name: String,
    #[pyo3(get)]
    pub query_2_name: String,
    #[pyo3(get)]
    pub homomorphism_exists: bool,
    #[pyo3(get)]
    pub homomorphism_detail: Option<String>,
    #[pyo3(get)]
    pub canonical_db_confirms: bool,
    #[pyo3(get)]
    pub chandra_merlin_consistent: bool,
    #[pyo3(get)]
    pub verdict: String,
    /// H1 tear magnitude: 0.0 means Chandra-Merlin is consistent,
    /// 1.0 means homomorphism and canonical-DB methods disagree.
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl ContainmentVerdict {
    #[new]
    #[allow(clippy::too_many_arguments)]
    fn new(
        query_1_name: String,
        query_2_name: String,
        homomorphism_exists: bool,
        homomorphism_detail: Option<String>,
        canonical_db_confirms: bool,
        chandra_merlin_consistent: bool,
        verdict: String,
        h1_tear: f64,
    ) -> Self {
        Self {
            query_1_name,
            query_2_name,
            homomorphism_exists,
            homomorphism_detail,
            canonical_db_confirms,
            chandra_merlin_consistent,
            verdict,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ContainmentVerdict({}, homo={}, canon={}, consistent={}, h1_tear={:.6})",
            self.verdict,
            self.homomorphism_exists,
            self.canonical_db_confirms,
            self.chandra_merlin_consistent,
            self.h1_tear,
        )
    }
}

/// Aggregate result of the full Lambda 622 evaluation.
#[pyclass]
#[derive(Clone, Debug)]
pub struct QueryContainmentEngineResult {
    #[pyo3(get)]
    pub lambda_id: String,
    #[pyo3(get)]
    pub system: String,
    #[pyo3(get)]
    pub total_tests: usize,
    #[pyo3(get)]
    pub containments_found: usize,
    #[pyo3(get)]
    pub non_containments: usize,
    #[pyo3(get)]
    pub chandra_merlin_agreements: usize,
    #[pyo3(get)]
    pub h1_equivalent_queries_bidir: bool,
    #[pyo3(get)]
    pub h2_strict_containment_one_dir: bool,
    #[pyo3(get)]
    pub h3_non_containment_counterexample: bool,
    #[pyo3(get)]
    pub h4_chandra_merlin_consistency: bool,
    #[pyo3(get)]
    pub all_hypotheses_passed: bool,
    #[pyo3(get)]
    pub theorem: String,
    #[pyo3(get)]
    pub invariant: String,
    #[pyo3(get)]
    pub verdict: String,
    /// H1 tear: aggregate -- 0.0 means all hypotheses pass, >0 means defects.
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl QueryContainmentEngineResult {
    fn __repr__(&self) -> String {
        format!(
            "QueryContainmentEngineResult(verdict={}, tests={}, containments={}, \
             h1_tear={:.6}, all_hyp={})",
            self.verdict,
            self.total_tests,
            self.containments_found,
            self.h1_tear,
            self.all_hypotheses_passed,
        )
    }
}

// ---------------------------------------------------------------------------
// 8. Internal Engine Logic
// ---------------------------------------------------------------------------

/// Check whether q1 subseteq q2 using both homomorphism search and
/// canonical database evaluation.
///
/// Chandra-Merlin: q1 subseteq q2  iff  homomorphism h: body(q2) -> body(q1).
/// Equivalently: q1 subseteq q2  iff  q1(D_{q2}) is non-empty.
fn check_containment(q1: &ConjunctiveQuery, q2: &ConjunctiveQuery) -> ContainmentVerdict {
    // Direction: to show q1 subseteq q2, we need h: body(q2) -> body(q1).
    let h = find_homomorphism(q2, q1);
    let homo_exists = h.is_some();
    let homo_detail: Option<String> = h.as_ref().map(|hom| hom.mapping_str());

    // Canonical database of q1: check if q2 returns the frozen head of q1 on D_{q1}
    let canon = build_canonical_database(q1);
    let canon_confirms = evaluate_query_on_canonical(q2, &canon, &q1.head_terms);

    // Chandra-Merlin consistency: both methods must agree
    let consistent = homo_exists == canon_confirms;

    let verdict_str = if homo_exists {
        format!("{} CONTAINED IN {}", q1.name, q2.name)
    } else {
        format!("{} NOT CONTAINED IN {}", q1.name, q2.name)
    };

    // h1_tear: 0.0 if consistent, 1.0 if Chandra-Merlin is violated
    let h1_tear = if consistent { 0.0 } else { 1.0 };

    ContainmentVerdict {
        query_1_name: q1.name.clone(),
        query_2_name: q2.name.clone(),
        homomorphism_exists: homo_exists,
        homomorphism_detail: homo_detail,
        canonical_db_confirms: canon_confirms,
        chandra_merlin_consistent: consistent,
        verdict: verdict_str,
        h1_tear,
    }
}

/// Build the example conjunctive queries from the Python forge.
///
/// Scenario: a simple relational database with R(x,y) and S(x,y).
fn build_example_queries() -> BTreeMap<String, ConjunctiveQuery> {
    let mut queries = BTreeMap::new();

    // Q1: SELECT x FROM R(x, y), R(y, z)
    // "Find x such that x->y->z forms a path of length 2 in R."
    queries.insert(
        "Q1".to_string(),
        ConjunctiveQuery {
            name: "Q1_path2".to_string(),
            head_terms: vec![Term::var("x")],
            body: vec![
                RelAtom::new("R".into(), vec![Term::var("x"), Term::var("y")]),
                RelAtom::new("R".into(), vec![Term::var("y"), Term::var("z")]),
            ],
        },
    );

    // Q2: SELECT x FROM R(x, y)
    // "Find x connected to some y."  Strictly more general: Q1 subseteq Q2.
    queries.insert(
        "Q2".to_string(),
        ConjunctiveQuery {
            name: "Q2_path1".to_string(),
            head_terms: vec![Term::var("x")],
            body: vec![RelAtom::new(
                "R".into(),
                vec![Term::var("x"), Term::var("y")],
            )],
        },
    );

    // Q3: SELECT x FROM R(x, y), R(y, x)
    // "Find x in a 2-cycle of R."
    queries.insert(
        "Q3".to_string(),
        ConjunctiveQuery {
            name: "Q3_cycle2".to_string(),
            head_terms: vec![Term::var("x")],
            body: vec![
                RelAtom::new("R".into(), vec![Term::var("x"), Term::var("y")]),
                RelAtom::new("R".into(), vec![Term::var("y"), Term::var("x")]),
            ],
        },
    );

    // Q4: SELECT x, y FROM R(x, y)
    queries.insert(
        "Q4".to_string(),
        ConjunctiveQuery {
            name: "Q4_edge".to_string(),
            head_terms: vec![Term::var("x"), Term::var("y")],
            body: vec![RelAtom::new(
                "R".into(),
                vec![Term::var("x"), Term::var("y")],
            )],
        },
    );

    // Q5: SELECT x, y FROM R(x, z), R(z, y)
    queries.insert(
        "Q5".to_string(),
        ConjunctiveQuery {
            name: "Q5_path2_both".to_string(),
            head_terms: vec![Term::var("x"), Term::var("y")],
            body: vec![
                RelAtom::new("R".into(), vec![Term::var("x"), Term::var("z")]),
                RelAtom::new("R".into(), vec![Term::var("z"), Term::var("y")]),
            ],
        },
    );

    // Q6: SELECT x FROM R(x, y), S(y, z)
    queries.insert(
        "Q6".to_string(),
        ConjunctiveQuery {
            name: "Q6_rs_join".to_string(),
            head_terms: vec![Term::var("x")],
            body: vec![
                RelAtom::new("R".into(), vec![Term::var("x"), Term::var("y")]),
                RelAtom::new("S".into(), vec![Term::var("y"), Term::var("z")]),
            ],
        },
    );

    // Q7: SELECT a FROM R(a, b), S(b, c) -- alpha-variant of Q6
    queries.insert(
        "Q7".to_string(),
        ConjunctiveQuery {
            name: "Q7_rs_join_renamed".to_string(),
            head_terms: vec![Term::var("a")],
            body: vec![
                RelAtom::new("R".into(), vec![Term::var("a"), Term::var("b")]),
                RelAtom::new("S".into(), vec![Term::var("b"), Term::var("c")]),
            ],
        },
    );

    queries
}

/// Run the full Lambda 622 evaluation: test containment scenarios and verify
/// the Chandra-Merlin theorem computationally.
fn run_evaluation_inner() -> QueryContainmentEngineResult {
    let queries = build_example_queries();
    let q1 = &queries["Q1"];
    let q2 = &queries["Q2"];
    let q3 = &queries["Q3"];
    let q4 = &queries["Q4"];
    let q5 = &queries["Q5"];
    let q6 = &queries["Q6"];
    let q7 = &queries["Q7"];

    let mut verdicts: Vec<ContainmentVerdict> = Vec::new();

    // Test 1: Q1 subseteq Q2 (path-2 contained in path-1)
    verdicts.push(check_containment(q1, q2));

    // Test 2: Q2 NOT subseteq Q1 (path-1 not contained in path-2)
    verdicts.push(check_containment(q2, q1));

    // Test 3: Q3 subseteq Q1 (cycle contained in path-2)
    verdicts.push(check_containment(q3, q1));

    // Test 4: Q1 NOT subseteq Q3 (path-2 not contained in cycle)
    verdicts.push(check_containment(q1, q3));

    // Test 5: Q5 NOT subseteq Q4 (2-hop pair not contained in direct edge)
    verdicts.push(check_containment(q5, q4));

    // Test 6: Q6 subseteq Q7 (alpha-variant: mutual containment part 1)
    verdicts.push(check_containment(q6, q7));

    // Test 7: Q7 subseteq Q6 (alpha-variant: mutual containment part 2)
    verdicts.push(check_containment(q7, q6));

    // --- Hypothesis Verification ---

    // H1: Equivalent queries (Q6, Q7) have homomorphisms in both directions.
    let h1_passed = verdicts[5].homomorphism_exists && verdicts[6].homomorphism_exists;

    // H2: Strictly contained (Q1 subseteq Q2, but Q2 not subseteq Q1).
    let h2_passed = verdicts[0].homomorphism_exists && !verdicts[1].homomorphism_exists;

    // H3: Non-containment yields a working canonical counterexample.
    let h3_passed = !verdicts[1].canonical_db_confirms;

    // H4: Chandra-Merlin consistency on ALL tests.
    let h4_passed = verdicts.iter().all(|v| v.chandra_merlin_consistent);

    let all_hypotheses = h1_passed && h2_passed && h3_passed && h4_passed;

    let containments_found = verdicts.iter().filter(|v| v.homomorphism_exists).count();
    let non_containments = verdicts.iter().filter(|v| !v.homomorphism_exists).count();
    let cm_agreements = verdicts
        .iter()
        .filter(|v| v.chandra_merlin_consistent)
        .count();

    // Aggregate h1_tear: number of failed hypotheses
    let failed_hyp_count = [h1_passed, h2_passed, h3_passed, h4_passed]
        .iter()
        .filter(|&&h| !h)
        .count();
    let h1_tear = failed_hyp_count as f64;

    let theorem = "Chandra-Merlin (1977): For conjunctive queries Q_1, Q_2, \
        the containment Q_1 subseteq Q_2 (i.e. Q_1(I) subseteq Q_2(I) \
        for every database instance I) holds if and only if there exists \
        a homomorphism h: body(Q_2) -> body(Q_1) mapping head(Q_2) to \
        head(Q_1). Categorically, this homomorphism is a natural \
        transformation eta: Q_2 => Q_1 between the pattern functors. \
        The canonical database D_{Q_2} (frozen body of Q_2) is the \
        universal test instance: Q_1 subseteq Q_2 iff Q_1(D_{Q_2}) \
        is non-empty."
        .to_string();

    let invariant = "Query containment for conjunctive queries is decidable (NP-complete) \
        and equivalent to homomorphism existence. The optimizer can use this: \
        if Q_1 subseteq Q_2 and Q_2 is cheaper to evaluate, rewrite Q_1 as \
        Q_2. The Kan extension preserves this structure: the optimal plan for \
        Q_1 factors through the optimal plan for Q_2 via the natural \
        transformation (homomorphism). No information is lost; the rewriting \
        is semantics-preserving by construction."
        .to_string();

    let verdict = if all_hypotheses {
        "VALID".to_string()
    } else {
        "INVALID".to_string()
    };

    QueryContainmentEngineResult {
        lambda_id: "query_containment_natural_transformation".to_string(),
        system: "Computer Science -- The Absolute Optimizer Core".to_string(),
        total_tests: verdicts.len(),
        containments_found,
        non_containments,
        chandra_merlin_agreements: cm_agreements,
        h1_equivalent_queries_bidir: h1_passed,
        h2_strict_containment_one_dir: h2_passed,
        h3_non_containment_counterexample: h3_passed,
        h4_chandra_merlin_consistency: h4_passed,
        all_hypotheses_passed: all_hypotheses,
        theorem,
        invariant,
        verdict,
        h1_tear,
    }
}

// ---------------------------------------------------------------------------
// 9. PyO3 Bridge Functions
// ---------------------------------------------------------------------------

/// Run the full Lambda 622 evaluation and return the aggregate result.
///
/// Tests multiple containment scenarios for conjunctive queries and verifies
/// the Chandra-Merlin theorem: homomorphism existence agrees with canonical
/// database evaluation in every case.
#[pyfunction]
pub fn evaluate_query_containment() -> QueryContainmentEngineResult {
    run_evaluation_inner()
}

/// Check whether q1 subseteq q2 for two conjunctive queries specified as JSON.
///
/// JSON format per query:
/// ```json
/// {
///   "name": "Q1",
///   "head": [{"kind": "Variable", "name": "x"}],
///   "body": [
///     {"relation": "R", "terms": [{"kind": "Variable", "name": "x"}, {"kind": "Variable", "name": "y"}]}
///   ]
/// }
/// ```
///
/// Returns a JSON string encoding the ContainmentVerdict.
#[pyfunction]
pub fn check_containment_json(q1_json: &str, q2_json: &str) -> PyResult<String> {
    let q1: ConjunctiveQuery = parse_query_json(q1_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid Q1 JSON: {}", e)))?;
    let q2: ConjunctiveQuery = parse_query_json(q2_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid Q2 JSON: {}", e)))?;

    let v = check_containment(&q1, &q2);

    let result = serde_json_mini_verdict(&v);
    Ok(result)
}

/// Quick check: does q1 subseteq q2?  Returns true/false.
#[pyfunction]
pub fn query_contained(q1_json: &str, q2_json: &str) -> PyResult<bool> {
    let q1: ConjunctiveQuery = parse_query_json(q1_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid Q1 JSON: {}", e)))?;
    let q2: ConjunctiveQuery = parse_query_json(q2_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid Q2 JSON: {}", e)))?;

    let h = find_homomorphism(&q2, &q1);
    Ok(h.is_some())
}

// ---------------------------------------------------------------------------
// 10. JSON Parsing Helpers (lightweight, no serde_json dependency)
// ---------------------------------------------------------------------------

/// Minimal JSON-like verdict serialization (avoids pulling full serde_json).
fn serde_json_mini_verdict(v: &ContainmentVerdict) -> String {
    format!(
        r#"{{"query_1":"{}","query_2":"{}","homomorphism_exists":{},"homomorphism_detail":{},"canonical_db_confirms":{},"chandra_merlin_consistent":{},"verdict":"{}","h1_tear":{:.6}}}"#,
        v.query_1_name,
        v.query_2_name,
        v.homomorphism_exists,
        v.homomorphism_detail
            .as_ref()
            .map(|s| format!("\"{}\"", s))
            .unwrap_or_else(|| "null".to_string()),
        v.canonical_db_confirms,
        v.chandra_merlin_consistent,
        v.verdict,
        v.h1_tear,
    )
}

/// Parse a conjunctive query from a minimal JSON representation.
///
/// Expected format:
/// ```json
/// {
///   "name": "Q1",
///   "head": [{"kind": "Variable", "name": "x"}],
///   "body": [{"relation": "R", "terms": [{"kind": "Variable", "name": "x"}]}]
/// }
/// ```
///
/// This is a lightweight parser to avoid a full serde_json dependency.
/// For production use, consider switching to serde_json.
fn parse_query_json(json: &str) -> Result<ConjunctiveQuery, String> {
    // Delegate to a simple key-value extraction.
    // This is intentionally simple; a full serde_json integration is preferred
    // for production but kept optional to minimize crate dependencies.

    let trimmed = json.trim();
    if !trimmed.starts_with('{') || !trimmed.ends_with('}') {
        return Err("Expected JSON object".to_string());
    }

    // Extract "name" field
    let name =
        extract_json_string(trimmed, "name").ok_or_else(|| "Missing 'name' field".to_string())?;

    // Extract "head" array
    let head_str =
        extract_json_array(trimmed, "head").ok_or_else(|| "Missing 'head' field".to_string())?;
    let head_terms = parse_terms_array(&head_str)?;

    // Extract "body" array
    let body_str =
        extract_json_array(trimmed, "body").ok_or_else(|| "Missing 'body' field".to_string())?;
    let body = parse_atoms_array(&body_str)?;

    if body.is_empty() {
        return Err(format!(
            "Query '{}' must have at least one body atom.",
            name
        ));
    }

    // Validate safety condition
    let body_vars = all_body_variables_inner(&body);
    for t in &head_terms {
        if t.is_variable() && !body_vars.contains(&t.name) {
            return Err(format!("Head variable ?{} not in body atoms.", t.name));
        }
    }

    Ok(ConjunctiveQuery {
        name,
        head_terms,
        body,
    })
}

/// Extract a string value for a given key from a JSON object string.
fn extract_json_string(json: &str, key: &str) -> Option<String> {
    let pattern = format!("\"{}\"", key);
    let idx = json.find(&pattern)?;
    let after_key = &json[idx + pattern.len()..];
    // Skip whitespace and colon
    let after_colon = after_key.trim_start().strip_prefix(':')?;
    let after_colon = after_colon.trim_start();
    if !after_colon.starts_with('"') {
        return None;
    }
    let value_start = 1; // skip opening quote
    let value_end = after_colon[value_start..].find('"')?;
    Some(after_colon[value_start..value_start + value_end].to_string())
}

/// Extract a JSON array (as raw string) for a given key.
fn extract_json_array(json: &str, key: &str) -> Option<String> {
    let pattern = format!("\"{}\"", key);
    let idx = json.find(&pattern)?;
    let after_key = &json[idx + pattern.len()..];
    let after_colon = after_key.trim_start().strip_prefix(':')?;
    let after_colon = after_colon.trim_start();
    if !after_colon.starts_with('[') {
        return None;
    }
    // Find matching closing bracket
    let mut depth = 0i32;
    let mut end = 0;
    for (i, ch) in after_colon.char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    end = i;
                    break;
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    Some(after_colon[..=end].to_string())
}

/// Parse a JSON array of term objects into Vec<Term>.
fn parse_terms_array(arr: &str) -> Result<Vec<Term>, String> {
    let inner = arr
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| "Invalid terms array".to_string())?;

    if inner.trim().is_empty() {
        return Ok(Vec::new());
    }

    let objects = split_json_objects(inner);
    let mut terms = Vec::new();
    for obj in objects {
        let kind_str =
            extract_json_string(&obj, "kind").ok_or_else(|| "Term missing 'kind'".to_string())?;
        let name =
            extract_json_string(&obj, "name").ok_or_else(|| "Term missing 'name'".to_string())?;
        let kind = match kind_str.as_str() {
            "Variable" => TermKind::Variable,
            "Constant" => TermKind::Constant,
            other => return Err(format!("Unknown TermKind: {}", other)),
        };
        terms.push(Term { kind, name });
    }
    Ok(terms)
}

/// Parse a JSON array of atom objects into Vec<RelAtom>.
fn parse_atoms_array(arr: &str) -> Result<Vec<RelAtom>, String> {
    let inner = arr
        .trim()
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| "Invalid atoms array".to_string())?;

    if inner.trim().is_empty() {
        return Ok(Vec::new());
    }

    let objects = split_json_objects(inner);
    let mut atoms = Vec::new();
    for obj in objects {
        let relation = extract_json_string(&obj, "relation")
            .ok_or_else(|| "Atom missing 'relation'".to_string())?;
        let terms_str =
            extract_json_array(&obj, "terms").ok_or_else(|| "Atom missing 'terms'".to_string())?;
        let terms = parse_terms_array(&terms_str)?;
        atoms.push(RelAtom { relation, terms });
    }
    Ok(atoms)
}

/// Split a comma-separated sequence of JSON objects (handles nested braces).
fn split_json_objects(s: &str) -> Vec<String> {
    let mut objects = Vec::new();
    let mut depth = 0i32;
    let mut start = None;
    for (i, ch) in s.char_indices() {
        match ch {
            '{' => {
                if depth == 0 {
                    start = Some(i);
                }
                depth += 1;
            }
            '}' => {
                depth -= 1;
                if depth == 0 {
                    if let Some(s_idx) = start {
                        objects.push(s[s_idx..=i].to_string());
                    }
                    start = None;
                }
            }
            _ => {}
        }
    }
    objects
}

// ---------------------------------------------------------------------------
// 11. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // ---- Helper constructors ----

    fn var(name: &str) -> Term {
        Term::var(name)
    }

    fn con(value: &str) -> Term {
        Term::constant(value)
    }

    fn atom(rel: &str, terms: Vec<Term>) -> RelAtom {
        RelAtom {
            relation: rel.to_string(),
            terms,
        }
    }

    fn cq(name: &str, head: Vec<Term>, body: Vec<RelAtom>) -> ConjunctiveQuery {
        ConjunctiveQuery {
            name: name.to_string(),
            head_terms: head,
            body,
        }
    }

    // ---- Term tests ----

    #[test]
    fn test_term_variable() {
        let t = var("x");
        assert!(t.is_variable());
        assert_eq!(t.kind, TermKind::Variable);
        assert_eq!(t.name, "x");
    }

    #[test]
    fn test_term_constant() {
        let t = con("alice");
        assert!(!t.is_variable());
        assert_eq!(t.kind, TermKind::Constant);
        assert_eq!(t.name, "alice");
    }

    // ---- Atom tests ----

    #[test]
    fn test_atom_variables() {
        let a = atom("R", vec![var("x"), con("1"), var("y")]);
        let vars = a.variables();
        assert!(vars.contains("x"));
        assert!(vars.contains("y"));
        assert!(!vars.contains("1"));
        assert_eq!(vars.len(), 2);
    }

    // ---- Homomorphism matching tests ----

    #[test]
    fn test_atom_matches_same_relation() {
        let src = atom("R", vec![var("x"), var("y")]);
        let tgt = atom("R", vec![var("a"), var("b")]);
        let result = atom_matches(&src, &tgt, &BTreeMap::new());
        assert!(result.is_some());
        let m = result.unwrap();
        assert_eq!(m["x"], var("a"));
        assert_eq!(m["y"], var("b"));
    }

    #[test]
    fn test_atom_matches_different_relation() {
        let src = atom("R", vec![var("x")]);
        let tgt = atom("S", vec![var("a")]);
        assert!(atom_matches(&src, &tgt, &BTreeMap::new()).is_none());
    }

    #[test]
    fn test_atom_matches_conflict() {
        let src = atom("R", vec![var("x"), var("x")]); // x appears twice
        let tgt = atom("R", vec![var("a"), var("b")]); // a != b
                                                       // x must map to both a and b -- conflict
        let result = atom_matches(&src, &tgt, &BTreeMap::new());
        assert!(result.is_none());
    }

    #[test]
    fn test_atom_matches_consistent_reuse() {
        let src = atom("R", vec![var("x"), var("x")]); // x appears twice
        let tgt = atom("R", vec![var("a"), var("a")]); // consistent: x -> a
        let result = atom_matches(&src, &tgt, &BTreeMap::new());
        assert!(result.is_some());
        assert_eq!(result.unwrap()["x"], var("a"));
    }

    #[test]
    fn test_atom_matches_constant_match() {
        let src = atom("R", vec![con("1"), var("x")]);
        let tgt = atom("R", vec![con("1"), var("a")]);
        let result = atom_matches(&src, &tgt, &BTreeMap::new());
        assert!(result.is_some());
    }

    #[test]
    fn test_atom_matches_constant_mismatch() {
        let src = atom("R", vec![con("1"), var("x")]);
        let tgt = atom("R", vec![con("2"), var("a")]);
        assert!(atom_matches(&src, &tgt, &BTreeMap::new()).is_none());
    }

    // ---- Containment tests (mirroring Python engine) ----

    #[test]
    fn test_q1_contained_in_q2() {
        // Q1: SELECT x FROM R(x,y), R(y,z)  -- path of length 2
        // Q2: SELECT x FROM R(x,y)           -- path of length 1
        // Q1 subseteq Q2: every 2-path starts with an edge
        let q1 = cq(
            "Q1",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("z")]),
            ],
        );
        let q2 = cq(
            "Q2",
            vec![var("x")],
            vec![atom("R", vec![var("x"), var("y")])],
        );

        // h: body(Q2) -> body(Q1)  -- map the single Q2 atom into Q1's first atom
        let h = find_homomorphism(&q2, &q1);
        assert!(h.is_some(), "Q1 should be contained in Q2");

        let v = check_containment(&q1, &q2);
        assert!(v.homomorphism_exists);
        assert!(v.canonical_db_confirms);
        assert!(v.chandra_merlin_consistent);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_q2_not_contained_in_q1() {
        // Q2 NOT subseteq Q1: a single edge is not always a 2-path
        let q1 = cq(
            "Q1",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("z")]),
            ],
        );
        let q2 = cq(
            "Q2",
            vec![var("x")],
            vec![atom("R", vec![var("x"), var("y")])],
        );

        let v = check_containment(&q2, &q1);
        assert!(!v.homomorphism_exists);
        assert!(!v.canonical_db_confirms);
        assert!(v.chandra_merlin_consistent);
    }

    #[test]
    fn test_q3_contained_in_q1() {
        // Q3: SELECT x FROM R(x,y), R(y,x) -- 2-cycle
        // Q1: SELECT x FROM R(x,y), R(y,z) -- 2-path
        // A cycle is a special case of a path (set z=x), so Q3 subseteq Q1.
        let q1 = cq(
            "Q1",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("z")]),
            ],
        );
        let q3 = cq(
            "Q3",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("x")]),
            ],
        );

        let v = check_containment(&q3, &q1);
        assert!(v.homomorphism_exists);
        assert!(v.canonical_db_confirms);
        assert!(v.chandra_merlin_consistent);
    }

    #[test]
    fn test_q1_not_contained_in_q3() {
        // Q1 NOT subseteq Q3: a path need not be a cycle
        let q1 = cq(
            "Q1",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("z")]),
            ],
        );
        let q3 = cq(
            "Q3",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("x")]),
            ],
        );

        let v = check_containment(&q1, &q3);
        assert!(!v.homomorphism_exists);
    }

    #[test]
    fn test_q5_not_contained_in_q4() {
        // Q4: SELECT x,y FROM R(x,y)       -- direct edge
        // Q5: SELECT x,y FROM R(x,z), R(z,y) -- 2-hop
        // Q5 NOT subseteq Q4: a 2-hop is not necessarily a direct edge.
        let q4 = cq(
            "Q4",
            vec![var("x"), var("y")],
            vec![atom("R", vec![var("x"), var("y")])],
        );
        let q5 = cq(
            "Q5",
            vec![var("x"), var("y")],
            vec![
                atom("R", vec![var("x"), var("z")]),
                atom("R", vec![var("z"), var("y")]),
            ],
        );

        let v = check_containment(&q5, &q4);
        assert!(!v.homomorphism_exists);
    }

    #[test]
    fn test_alpha_variant_mutual_containment() {
        // Q6: SELECT x FROM R(x,y), S(y,z)
        // Q7: SELECT a FROM R(a,b), S(b,c)
        // These are alpha-variants: Q6 subseteq Q7 and Q7 subseteq Q6.
        let q6 = cq(
            "Q6",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("S", vec![var("y"), var("z")]),
            ],
        );
        let q7 = cq(
            "Q7",
            vec![var("a")],
            vec![
                atom("R", vec![var("a"), var("b")]),
                atom("S", vec![var("b"), var("c")]),
            ],
        );

        let v67 = check_containment(&q6, &q7);
        let v76 = check_containment(&q7, &q6);

        assert!(v67.homomorphism_exists, "Q6 should be contained in Q7");
        assert!(v76.homomorphism_exists, "Q7 should be contained in Q6");
        assert!(v67.chandra_merlin_consistent);
        assert!(v76.chandra_merlin_consistent);
    }

    // ---- Canonical database tests ----

    #[test]
    fn test_canonical_database_construction() {
        let q = cq(
            "Q1",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("z")]),
            ],
        );
        let canon = build_canonical_database(&q);
        assert_eq!(canon.source_query_name, "Q1");
        assert_eq!(canon.tuples.len(), 2);
        assert_eq!(canon.tuples[0].0, "R");
        assert_eq!(canon.tuples[0].1, vec!["x", "y"]);
        assert_eq!(canon.tuples[1].1, vec!["y", "z"]);
    }

    #[test]
    fn test_canonical_db_self_evaluation() {
        // Q evaluated on its own canonical DB must return non-empty
        let q = cq(
            "Q1",
            vec![var("x")],
            vec![
                atom("R", vec![var("x"), var("y")]),
                atom("R", vec![var("y"), var("z")]),
            ],
        );
        let canon = build_canonical_database(&q);
        assert!(
            evaluate_query_on_canonical(&q, &canon, &q.head_terms),
            "A query must evaluate to non-empty on its own canonical DB"
        );
    }

    // ---- Full engine test ----

    #[test]
    fn test_full_evaluation_all_hypotheses_pass() {
        let result = run_evaluation_inner();

        assert_eq!(result.lambda_id, "query_containment_natural_transformation");
        assert_eq!(result.total_tests, 7);
        assert_eq!(result.verdict, "VALID");
        assert!(result.all_hypotheses_passed);
        assert!(result.h1_equivalent_queries_bidir);
        assert!(result.h2_strict_containment_one_dir);
        assert!(result.h3_non_containment_counterexample);
        assert!(result.h4_chandra_merlin_consistency);
        assert!((result.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_full_evaluation_numerical_evidence() {
        let result = run_evaluation_inner();

        // From Python: 4 containments found, 3 non-containments, 7 CM agreements
        assert_eq!(result.containments_found, 4);
        assert_eq!(result.non_containments, 3);
        assert_eq!(result.chandra_merlin_agreements, 7);
    }

    // ---- Homomorphism apply tests ----

    #[test]
    fn test_homomorphism_apply_to_atom() {
        let mut mapping = BTreeMap::new();
        mapping.insert("x".to_string(), var("a"));
        mapping.insert("y".to_string(), var("b"));

        let h = Homomorphism {
            source_query: "Q1".to_string(),
            target_query: "Q2".to_string(),
            mapping,
        };

        let src_atom = atom("R", vec![var("x"), var("y")]);
        let mapped = h.apply_to_atom(&src_atom);
        assert_eq!(mapped.relation, "R");
        assert_eq!(mapped.terms[0], var("a"));
        assert_eq!(mapped.terms[1], var("b"));
    }

    #[test]
    fn test_homomorphism_preserves_constants() {
        let mapping = BTreeMap::new();
        let h = Homomorphism {
            source_query: "Q1".to_string(),
            target_query: "Q2".to_string(),
            mapping,
        };

        let c = con("42");
        let result = h.apply_to_term(&c);
        assert_eq!(result, con("42"));
    }

    // ---- JSON parsing tests ----

    #[test]
    fn test_parse_query_json_roundtrip() {
        let json = r#"{"name": "Q1", "head": [{"kind": "Variable", "name": "x"}], "body": [{"relation": "R", "terms": [{"kind": "Variable", "name": "x"}, {"kind": "Variable", "name": "y"}]}]}"#;
        let q = parse_query_json(json);
        assert!(q.is_ok());
        let q = q.unwrap();
        assert_eq!(q.name, "Q1");
        assert_eq!(q.head_terms.len(), 1);
        assert_eq!(q.body.len(), 1);
        assert_eq!(q.body[0].relation, "R");
        assert_eq!(q.body[0].terms.len(), 2);
    }

    #[test]
    fn test_parse_query_json_empty_body_error() {
        let json = r#"{"name": "Q1", "head": [{"kind": "Variable", "name": "x"}], "body": []}"#;
        let result = parse_query_json(json);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("at least one body atom"));
    }

    #[test]
    fn test_parse_query_json_safety_violation() {
        // Head variable ?z not in body
        let json = r#"{"name": "Q1", "head": [{"kind": "Variable", "name": "z"}], "body": [{"relation": "R", "terms": [{"kind": "Variable", "name": "x"}]}]}"#;
        let result = parse_query_json(json);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("not in body"));
    }

    // ---- Edge case: query with constants ----

    #[test]
    fn test_containment_with_constants() {
        // Q_a: SELECT x FROM R(x, 'alice')
        // Q_b: SELECT x FROM R(x, y)
        // Q_a subseteq Q_b: fixing y='alice' is more restrictive
        let q_a = cq(
            "QA",
            vec![var("x")],
            vec![atom("R", vec![var("x"), con("alice")])],
        );
        let q_b = cq(
            "QB",
            vec![var("x")],
            vec![atom("R", vec![var("x"), var("y")])],
        );

        let v = check_containment(&q_a, &q_b);
        assert!(
            v.homomorphism_exists,
            "QA (with constant) should be contained in QB"
        );
        assert!(v.chandra_merlin_consistent);
    }

    #[test]
    fn test_containment_constant_blocks_reverse() {
        // Q_b NOT subseteq Q_a: Q_b is more general
        let q_a = cq(
            "QA",
            vec![var("x")],
            vec![atom("R", vec![var("x"), con("alice")])],
        );
        let q_b = cq(
            "QB",
            vec![var("x")],
            vec![atom("R", vec![var("x"), var("y")])],
        );

        let v = check_containment(&q_b, &q_a);
        assert!(!v.homomorphism_exists, "QB should NOT be contained in QA");
    }
}
