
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

#[pyclass]
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TermKind {
    Variable,
    Constant,
}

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

    #[staticmethod]
    fn var(name: &str) -> Self {
        Self {
            kind: TermKind::Variable,
            name: name.to_string(),
        }
    }

    #[staticmethod]
    fn constant(value: &str) -> Self {
        Self {
            kind: TermKind::Constant,
            name: value.to_string(),
        }
    }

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

#[allow(dead_code)]
fn head_variable_names(q: &ConjunctiveQuery) -> BTreeSet<String> {
    q.head_terms
        .iter()
        .filter(|t| t.is_variable())
        .map(|t| t.name.clone())
        .collect()
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct Homomorphism {
    #[pyo3(get)]
    pub source_query: String,
    #[pyo3(get)]
    pub target_query: String,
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
    #[allow(dead_code)]
    fn apply_to_term(&self, term: &Term) -> Term {
        if term.is_variable() {
            self.mapping
                .get(&term.name)
                .cloned()
                .unwrap_or_else(|| term.clone())
        } else {
            term.clone()
        }
    }

    #[allow(dead_code)]
    fn apply_to_atom(&self, atom: &RelAtom) -> RelAtom {
        let mapped_terms: Vec<Term> = atom.terms.iter().map(|t| self.apply_to_term(t)).collect();
        RelAtom {
            relation: atom.relation.clone(),
            terms: mapped_terms,
        }
    }
}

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
            if t_term != s_term {
                return None;
            }
        }
    }
    Some(extended)
}

fn search_homomorphism(
    source_atoms: &[RelAtom],
    target_atoms: &[RelAtom],
    atom_index: usize,
    partial: &BTreeMap<String, Term>,
    source_head: &[Term],
    target_head: &[Term],
) -> Option<BTreeMap<String, Term>> {
    if atom_index >= source_atoms.len() {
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

#[pyclass]
#[derive(Clone, Debug)]
pub struct CanonicalDatabase {
    #[pyo3(get)]
    pub source_query_name: String,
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

pub fn evaluate_query_on_canonical(
    query: &ConjunctiveQuery,
    canon: &CanonicalDatabase,
    expected_head: &[Term],
) -> bool {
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

fn check_containment(q1: &ConjunctiveQuery, q2: &ConjunctiveQuery) -> ContainmentVerdict {
    let h = find_homomorphism(q2, q1);
    let homo_exists = h.is_some();
    let homo_detail: Option<String> = h.as_ref().map(|hom| hom.mapping_str());

    let canon = build_canonical_database(q1);
    let canon_confirms = evaluate_query_on_canonical(q2, &canon, &q1.head_terms);

    let consistent = homo_exists == canon_confirms;

    let verdict_str = if homo_exists {
        format!("{} CONTAINED IN {}", q1.name, q2.name)
    } else {
        format!("{} NOT CONTAINED IN {}", q1.name, q2.name)
    };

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

fn build_example_queries() -> BTreeMap<String, ConjunctiveQuery> {
    let mut queries = BTreeMap::new();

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

    verdicts.push(check_containment(q1, q2));

    verdicts.push(check_containment(q2, q1));

    verdicts.push(check_containment(q3, q1));

    verdicts.push(check_containment(q1, q3));

    verdicts.push(check_containment(q5, q4));

    verdicts.push(check_containment(q6, q7));

    verdicts.push(check_containment(q7, q6));

    let h1_passed = verdicts[5].homomorphism_exists && verdicts[6].homomorphism_exists;

    let h2_passed = verdicts[0].homomorphism_exists && !verdicts[1].homomorphism_exists;

    let h3_passed = !verdicts[1].canonical_db_confirms;

    let h4_passed = verdicts.iter().all(|v| v.chandra_merlin_consistent);

    let all_hypotheses = h1_passed && h2_passed && h3_passed && h4_passed;

    let containments_found = verdicts.iter().filter(|v| v.homomorphism_exists).count();
    let non_containments = verdicts.iter().filter(|v| !v.homomorphism_exists).count();
    let cm_agreements = verdicts
        .iter()
        .filter(|v| v.chandra_merlin_consistent)
        .count();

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

#[pyfunction]
pub fn evaluate_query_containment() -> QueryContainmentEngineResult {
    run_evaluation_inner()
}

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

#[pyfunction]
pub fn query_contained(q1_json: &str, q2_json: &str) -> PyResult<bool> {
    let q1: ConjunctiveQuery = parse_query_json(q1_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid Q1 JSON: {}", e)))?;
    let q2: ConjunctiveQuery = parse_query_json(q2_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid Q2 JSON: {}", e)))?;

    let h = find_homomorphism(&q2, &q1);
    Ok(h.is_some())
}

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

fn parse_query_json(json: &str) -> Result<ConjunctiveQuery, String> {

    let trimmed = json.trim();
    if !trimmed.starts_with('{') || !trimmed.ends_with('}') {
        return Err("Expected JSON object".to_string());
    }

    let name =
        extract_json_string(trimmed, "name").ok_or_else(|| "Missing 'name' field".to_string())?;

    let head_str =
        extract_json_array(trimmed, "head").ok_or_else(|| "Missing 'head' field".to_string())?;
    let head_terms = parse_terms_array(&head_str)?;

    let body_str =
        extract_json_array(trimmed, "body").ok_or_else(|| "Missing 'body' field".to_string())?;
    let body = parse_atoms_array(&body_str)?;

    if body.is_empty() {
        return Err(format!(
            "Query '{}' must have at least one body atom.",
            name
        ));
    }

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

fn extract_json_string(json: &str, key: &str) -> Option<String> {
    let pattern = format!("\"{}\"", key);
    let idx = json.find(&pattern)?;
    let after_key = &json[idx + pattern.len()..];
    let after_colon = after_key.trim_start().strip_prefix(':')?;
    let after_colon = after_colon.trim_start();
    if !after_colon.starts_with('"') {
        return None;
    }
    let value_start = 1; // skip opening quote
    let value_end = after_colon[value_start..].find('"')?;
    Some(after_colon[value_start..value_start + value_end].to_string())
}

fn extract_json_array(json: &str, key: &str) -> Option<String> {
    let pattern = format!("\"{}\"", key);
    let idx = json.find(&pattern)?;
    let after_key = &json[idx + pattern.len()..];
    let after_colon = after_key.trim_start().strip_prefix(':')?;
    let after_colon = after_colon.trim_start();
    if !after_colon.starts_with('[') {
        return None;
    }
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

#[cfg(test)]
mod tests {
    use super::*;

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

    #[test]
    fn test_atom_variables() {
        let a = atom("R", vec![var("x"), con("1"), var("y")]);
        let vars = a.variables();
        assert!(vars.contains("x"));
        assert!(vars.contains("y"));
        assert!(!vars.contains("1"));
        assert_eq!(vars.len(), 2);
    }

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

    #[test]
    fn test_q1_contained_in_q2() {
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

        assert_eq!(result.containments_found, 4);
        assert_eq!(result.non_containments, 3);
        assert_eq!(result.chandra_merlin_agreements, 7);
    }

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
        let json = r#"{"name": "Q1", "head": [{"kind": "Variable", "name": "z"}], "body": [{"relation": "R", "terms": [{"kind": "Variable", "name": "x"}]}]}"#;
        let result = parse_query_json(json);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("not in body"));
    }

    #[test]
    fn test_containment_with_constants() {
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
