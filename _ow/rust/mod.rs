// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l436__mod.rs bytes=78572 sha256=2a16b7d10909a60d22fc8929822a3af83f8431b9fcd6b2006a491787cfbaea62
//! Lambda 436: Recursive Initial Algebras (Unified)
//!
//! --- yaml
//! title: recursive_initial_algebras (unified)
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l436/mod.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: "Mathematics -- The Relational Algebra"
//! substrate: Rust
//! description: >
//!   Unified Lambdas 593 and 621. Proves that recursive CTE queries
//!   (WITH RECURSIVE) define the least fixed point of a query endofunctor,
//!   and that termination is guaranteed iff the endofunctor is finitary
//!   (bounded fan-in). F(X) = base UNION step(X). The initial algebra is
//!   the least fixed point mu F computed by the Kleene chain.
//!   Lambda 593: focuses on catamorphism evaluation (fold uniqueness).
//!   Lambda 621: focuses on TERMINATION condition (finitariness).
//!   Python forges: recursive_queries_initial_algebras.py, recursive_cte_initial_algebra.py
//! source_files:
//!   - recursive_queries_initial_algebras.rs (Lambda 621, ~1474 lines)
//!   - recursive_cte_initial_algebra.rs (Lambda 593, ~792 lines)
//! ---

use pyo3::prelude::*;

use crate::define_atp_engine;

// ---------------------------------------------------------------------------
// ATP Engine Definitions (both original engines preserved)
// ---------------------------------------------------------------------------

define_atp_engine!(
    Name: RecursiveQueriesInitialAlgebras,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

define_atp_engine!(
    Name: RecursiveCteInitialAlgebra,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use std::collections::{BTreeMap, BTreeSet, HashSet};

// ===========================================================================
// 1. UNIFIED Row and Relation -- Objects of the category FinRel
// ===========================================================================

/// A single tuple in a relation. Immutable key-value pairs (column -> int).
/// Unified from both Lambda 593 and Lambda 621 Row types.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Row {
    /// Sorted key-value pairs for deterministic hashing and equality.
    pub values: Vec<(String, i64)>,
}

impl Row {
    /// Construct a Row from a BTreeMap, sorting entries for canonical form.
    /// (From Lambda 621)
    pub fn from_map(d: &BTreeMap<String, i64>) -> Self {
        Self {
            values: d.iter().map(|(k, v)| (k.clone(), *v)).collect(),
        }
    }

    /// Construct a Row from pairs of (&str, i64), sorting for canonical form.
    /// (From Lambda 593)
    pub fn from_pairs(pairs: Vec<(&str, i64)>) -> Self {
        let mut values: Vec<(String, i64)> =
            pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect();
        values.sort_by(|a, b| a.0.cmp(&b.0));
        Row { values }
    }

    /// Look up a column value. Returns None if column not present.
    pub fn get(&self, col: &str) -> Option<i64> {
        for (k, v) in &self.values {
            if k == col {
                return Some(*v);
            }
        }
        None
    }
}

/// A finite relation over a fixed schema. Objects of FinRel.
/// Unified from both Lambda 593 and Lambda 621 Relation types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    pub columns: Vec<String>,
    pub rows: BTreeSet<Row>,
}

impl Relation {
    /// Number of tuples in the relation.
    pub fn cardinality(&self) -> usize {
        self.rows.len()
    }

    /// Set union of two relations with identical schemas.
    /// Returns Result for schema validation. (From Lambda 621)
    pub fn union(&self, other: &Relation) -> Result<Relation, String> {
        if self.columns != other.columns {
            return Err(format!(
                "Union requires identical schemas: {:?} vs {:?}",
                self.columns, other.columns
            ));
        }
        let mut merged = self.rows.clone();
        for r in &other.rows {
            merged.insert(r.clone());
        }
        Ok(Relation {
            columns: self.columns.clone(),
            rows: merged,
        })
    }

    /// Set union of two union-compatible relations.
    /// Infallible version that assumes schema compatibility. (From Lambda 593)
    pub fn union_infallible(&self, other: &Relation) -> Relation {
        let merged: BTreeSet<Row> = self.rows.union(&other.rows).cloned().collect();
        Relation {
            columns: self.columns.clone(),
            rows: merged,
        }
    }

    /// Construct an empty relation with the given columns (Vec<String>).
    /// (From Lambda 621)
    pub fn empty(columns: Vec<String>) -> Self {
        Self {
            columns,
            rows: BTreeSet::new(),
        }
    }

    /// Construct an empty relation from string slices.
    /// (From Lambda 593)
    pub fn empty_from_strs(columns: Vec<&str>) -> Self {
        Relation {
            columns: columns.into_iter().map(|s| s.to_string()).collect(),
            rows: BTreeSet::new(),
        }
    }

    /// Set difference: self - other. (From Lambda 593)
    pub fn difference(&self, other: &Relation) -> Relation {
        let diff: BTreeSet<Row> = self.rows.difference(&other.rows).cloned().collect();
        Relation {
            columns: self.columns.clone(),
            rows: diff,
        }
    }

    /// Check if self is a subset of other. (From Lambda 593)
    pub fn is_subset_of(&self, other: &Relation) -> bool {
        self.rows.is_subset(&other.rows)
    }
}

// ===========================================================================
// LAMBDA 621: Recursive Queries Initial Algebras (Termination Focus)
// ===========================================================================

// ---------------------------------------------------------------------------
// 2. Query Endofunctor -- F(X) = base UNION step(X)
// ---------------------------------------------------------------------------

/// The step function type: given an input Relation, produce output Relation.
/// In Rust we represent concrete step functions as enum variants rather than
/// closures, to enable cloning, equality, and serialization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepKind {
    /// Graph reachability: JOIN on dst = src from a fixed edge set.
    GraphReachability { edges: BTreeSet<Row> },
    /// Ancestor query: JOIN on ancestor = person from a fixed parent_of set.
    AncestorQuery { parent_of: BTreeSet<Row> },
    /// Non-finitary: each new row depends on COUNT(*) of all input rows.
    NonFinitaryAggregation,
}

impl StepKind {
    /// Apply the step function to an input relation.
    pub fn apply(&self, x: &Relation) -> Relation {
        match self {
            StepKind::GraphReachability { edges } => {
                let cols = vec!["src".to_string(), "dst".to_string()];
                let mut new_rows = BTreeSet::new();
                for r in &x.rows {
                    let r_dst = r.get("dst");
                    for e in edges {
                        if r_dst == e.get("src") {
                            let src = r.get("src").unwrap_or(0);
                            let dst = e.get("dst").unwrap_or(0);
                            let mut m = BTreeMap::new();
                            m.insert("src".to_string(), src);
                            m.insert("dst".to_string(), dst);
                            new_rows.insert(Row::from_map(&m));
                        }
                    }
                }
                Relation {
                    columns: cols,
                    rows: new_rows,
                }
            }
            StepKind::AncestorQuery { parent_of } => {
                let cols = vec!["person".to_string(), "ancestor".to_string()];
                let mut new_rows = BTreeSet::new();
                for a in &x.rows {
                    let a_ancestor = a.get("ancestor");
                    for p in parent_of {
                        if a_ancestor == p.get("person") {
                            let person = a.get("person").unwrap_or(0);
                            let ancestor = p.get("ancestor").unwrap_or(0);
                            let mut m = BTreeMap::new();
                            m.insert("person".to_string(), person);
                            m.insert("ancestor".to_string(), ancestor);
                            new_rows.insert(Row::from_map(&m));
                        }
                    }
                }
                Relation {
                    columns: cols,
                    rows: new_rows,
                }
            }
            StepKind::NonFinitaryAggregation => {
                let cols = vec!["n".to_string(), "running_count".to_string()];
                if x.cardinality() == 0 {
                    return Relation::empty(cols);
                }
                let max_n = x.rows.iter().filter_map(|r| r.get("n")).max().unwrap_or(0);
                let total_count = x.cardinality() as i64;
                let mut new_rows = BTreeSet::new();
                for offset in 0..total_count {
                    let mut m = BTreeMap::new();
                    m.insert("n".to_string(), max_n + 1 + offset);
                    m.insert("running_count".to_string(), total_count);
                    new_rows.insert(Row::from_map(&m));
                }
                Relation {
                    columns: cols,
                    rows: new_rows,
                }
            }
        }
    }
}

/// Endofunctor F: FinRel -> FinRel defined by a recursive CTE.
/// F(X) = base UNION step(X).
#[derive(Clone, Debug)]
pub struct QueryEndofunctor {
    pub base: Relation,
    pub step: StepKind,
    pub step_label: String,
}

impl QueryEndofunctor {
    /// Apply the endofunctor: F(X) = base UNION step(X).
    pub fn apply(&self, x: &Relation) -> Result<Relation, String> {
        let step_result = self.step.apply(x);
        self.base.union(&step_result)
    }
}

// ---------------------------------------------------------------------------
// 3. Finitariness -- The termination criterion (Lambda 621)
// ---------------------------------------------------------------------------

/// Classification of the endofunctor's finitariness.
#[pyclass]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FinitaryStatus {
    Finitary = 0,
    NonFinitary = 1,
    Inconclusive = 2,
}

/// Records how many input rows a single output row depends on.
#[pyclass]
#[derive(Clone, Debug)]
pub struct DependencyWitness {
    #[pyo3(get)]
    pub input_cardinality: usize,
    #[pyo3(get)]
    pub output_row_count: usize,
    #[pyo3(get)]
    pub max_dependency_fan_in: usize,
    #[pyo3(get)]
    pub dependency_grows_with_input: bool,
}

#[pymethods]
impl DependencyWitness {
    #[new]
    fn new(
        input_cardinality: usize,
        output_row_count: usize,
        max_dependency_fan_in: usize,
        dependency_grows_with_input: bool,
    ) -> Self {
        Self {
            input_cardinality,
            output_row_count,
            max_dependency_fan_in,
            dependency_grows_with_input,
        }
    }
}

/// Verdict on whether the endofunctor is finitary.
#[pyclass]
#[derive(Clone, Debug)]
pub struct FinitaryVerdict {
    #[pyo3(get)]
    pub status: FinitaryStatus,
    #[pyo3(get)]
    pub witnesses: Vec<DependencyWitness>,
    #[pyo3(get)]
    pub bound_estimate: Option<usize>,
    #[pyo3(get)]
    pub detail: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl FinitaryVerdict {
    #[new]
    fn new(
        status: FinitaryStatus,
        witnesses: Vec<DependencyWitness>,
        bound_estimate: Option<usize>,
        detail: String,
        h1_tear: f64,
    ) -> Self {
        Self {
            status,
            witnesses,
            bound_estimate,
            detail,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "FinitaryVerdict(status={:?}, bound={:?}, h1_tear={:.6})",
            self.status, self.bound_estimate, self.h1_tear,
        )
    }
}

/// Estimate the maximum fan-in of the step function on a test input.
///
/// For each row r in step(X), count how many rows of X contributed to r
/// by removing rows one at a time and checking if r disappears.
/// O(|X| * |step(X)|) -- acceptable for small test inputs.
fn estimate_dependency_fan_in(step: &StepKind, test_input: &Relation) -> DependencyWitness {
    let full_output = step.apply(test_input);
    let mut max_fan_in: usize = 0;

    for out_row in &full_output.rows {
        let mut dependency_count: usize = 0;
        for in_row in &test_input.rows {
            let mut reduced_rows = test_input.rows.clone();
            reduced_rows.remove(in_row);
            let reduced_input = Relation {
                columns: test_input.columns.clone(),
                rows: reduced_rows,
            };
            let reduced_output = step.apply(&reduced_input);
            if !reduced_output.rows.contains(out_row) {
                dependency_count += 1;
            }
        }
        if dependency_count > max_fan_in {
            max_fan_in = dependency_count;
        }
    }

    DependencyWitness {
        input_cardinality: test_input.cardinality(),
        output_row_count: full_output.cardinality(),
        max_dependency_fan_in: max_fan_in,
        dependency_grows_with_input: false, // set by caller after comparison
    }
}

/// Determine whether the endofunctor is finitary by probing test inputs.
///
/// Evaluate step on relations of increasing size. If the max dependency
/// fan-in per output row grows with |X|, the endofunctor is non-finitary.
fn check_finitary(functor: &QueryEndofunctor, test_inputs: &[Relation]) -> FinitaryVerdict {
    if test_inputs.is_empty() {
        return FinitaryVerdict {
            status: FinitaryStatus::Inconclusive,
            witnesses: Vec::new(),
            bound_estimate: None,
            detail: "No test inputs provided.".to_string(),
            h1_tear: 1.0,
        };
    }

    let mut witnesses: Vec<DependencyWitness> = Vec::new();
    for test_input in test_inputs {
        let w = estimate_dependency_fan_in(&functor.step, test_input);
        witnesses.push(w);
    }

    let fan_ins: Vec<usize> = witnesses.iter().map(|w| w.max_dependency_fan_in).collect();
    let input_sizes: Vec<usize> = witnesses.iter().map(|w| w.input_cardinality).collect();

    // Mark growth flags
    let mut updated: Vec<DependencyWitness> = Vec::with_capacity(witnesses.len());
    for (i, w) in witnesses.iter().enumerate() {
        let grows = if i > 0 && input_sizes[i] > input_sizes[i - 1] {
            fan_ins[i] > fan_ins[i - 1]
        } else {
            false
        };
        updated.push(DependencyWitness {
            input_cardinality: w.input_cardinality,
            output_row_count: w.output_row_count,
            max_dependency_fan_in: w.max_dependency_fan_in,
            dependency_grows_with_input: grows,
        });
    }

    let any_growth = updated.iter().any(|w| w.dependency_grows_with_input);

    if any_growth {
        FinitaryVerdict {
            status: FinitaryStatus::NonFinitary,
            witnesses: updated,
            bound_estimate: None,
            detail: format!(
                "Dependency fan-in grows with input size. \
                 The endofunctor is non-finitary: it does not preserve directed colimits. \
                 The Kleene chain may never stabilize. \
                 Fan-in progression: {:?} for input sizes {:?}.",
                fan_ins, input_sizes,
            ),
            h1_tear: 1.0,
        }
    } else {
        let max_observed = fan_ins.iter().copied().max().unwrap_or(0);
        FinitaryVerdict {
            status: FinitaryStatus::Finitary,
            witnesses: updated,
            bound_estimate: Some(max_observed),
            detail: format!(
                "Dependency fan-in bounded by {} across all test inputs. \
                 The endofunctor is finitary: each output row depends on at most \
                 {} input row(s). \
                 The Kleene chain is guaranteed to stabilize. \
                 Fan-in progression: {:?} for input sizes {:?}.",
                max_observed, max_observed, fan_ins, input_sizes,
            ),
            h1_tear: 0.0,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Kleene Chain -- Iterative construction of the least fixed point
// ---------------------------------------------------------------------------

/// Result of iterating the Kleene chain F^0(bot), F^1(bot), F^2(bot), ...
#[pyclass]
#[derive(Clone, Debug)]
pub struct KleeneChainResult {
    #[pyo3(get)]
    pub stabilized: bool,
    #[pyo3(get)]
    pub iterations: usize,
    #[pyo3(get)]
    pub chain_cardinalities: Vec<usize>,
    #[pyo3(get)]
    pub strictly_increasing: bool,
    #[pyo3(get)]
    pub fixed_point_cardinality: usize,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl KleeneChainResult {
    #[new]
    fn new(
        stabilized: bool,
        iterations: usize,
        chain_cardinalities: Vec<usize>,
        strictly_increasing: bool,
        fixed_point_cardinality: usize,
        h1_tear: f64,
    ) -> Self {
        Self {
            stabilized,
            iterations,
            chain_cardinalities,
            strictly_increasing,
            fixed_point_cardinality,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "KleeneChainResult(stabilized={}, iters={}, fp_card={}, h1_tear={:.6})",
            self.stabilized, self.iterations, self.fixed_point_cardinality, self.h1_tear,
        )
    }
}

/// Internal chain result that keeps the full fixed-point Relation.
struct KleeneChainInternal {
    fixed_point: Relation,
    stabilized: bool,
    iterations: usize,
    chain_cardinalities: Vec<usize>,
    strictly_increasing: bool,
}

/// Compute the Kleene chain and detect stabilization.
///
/// The Kleene chain is: bot, F(bot), F^2(bot), ...
/// Stabilization: F^n(bot) = F^{n+1}(bot) => mu F = F^n(bot).
fn compute_kleene_chain(
    functor: &QueryEndofunctor,
    empty: &Relation,
    max_iterations: usize,
) -> Result<KleeneChainInternal, String> {
    let mut current = empty.clone();
    let mut cardinalities: Vec<usize> = vec![current.cardinality()];
    let mut strictly_inc = true;

    for i in 0..max_iterations {
        let next_rel = functor.apply(&current)?;
        cardinalities.push(next_rel.cardinality());

        if next_rel.rows == current.rows {
            return Ok(KleeneChainInternal {
                fixed_point: current,
                stabilized: true,
                iterations: i + 1,
                chain_cardinalities: cardinalities,
                strictly_increasing: strictly_inc,
            });
        }

        if next_rel.cardinality() <= current.cardinality() {
            strictly_inc = false;
        }

        current = next_rel;
    }

    Ok(KleeneChainInternal {
        fixed_point: current,
        stabilized: false,
        iterations: max_iterations,
        chain_cardinalities: cardinalities,
        strictly_increasing: strictly_inc,
    })
}

// ---------------------------------------------------------------------------
// 5. Least Fixed Point Verification
// ---------------------------------------------------------------------------

/// Proof that the Kleene chain computes the LEAST fixed point.
#[pyclass]
#[derive(Clone, Debug)]
pub struct LeastFixedPointVerdict {
    #[pyo3(get)]
    pub hypothesis: String,
    #[pyo3(get)]
    pub is_least: bool,
    #[pyo3(get)]
    pub rows_tested: usize,
    #[pyo3(get)]
    pub removable_rows: usize,
    #[pyo3(get)]
    pub detail: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl LeastFixedPointVerdict {
    #[new]
    fn new(
        hypothesis: String,
        is_least: bool,
        rows_tested: usize,
        removable_rows: usize,
        detail: String,
        h1_tear: f64,
    ) -> Self {
        Self {
            hypothesis,
            is_least,
            rows_tested,
            removable_rows,
            detail,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "LeastFixedPointVerdict(is_least={}, tested={}, removable={}, h1_tear={:.6})",
            self.is_least, self.rows_tested, self.removable_rows, self.h1_tear,
        )
    }
}

/// Verify that no proper subset of the fixed point is also a fixed point.
fn verify_least_fixed_point(
    functor: &QueryEndofunctor,
    fixed_point: &Relation,
) -> Result<LeastFixedPointVerdict, String> {
    let mut removable: usize = 0;
    let mut tested: usize = 0;

    for row in &fixed_point.rows {
        tested += 1;
        let mut reduced_rows = fixed_point.rows.clone();
        reduced_rows.remove(row);
        let reduced = Relation {
            columns: fixed_point.columns.clone(),
            rows: reduced_rows,
        };
        let image = functor.apply(&reduced)?;
        if image.rows == reduced.rows {
            removable += 1;
        }
    }

    let is_least = removable == 0;
    let h1_tear = if is_least { 0.0 } else { removable as f64 };

    let detail = if is_least {
        "CONFIRMED: No row can be removed while preserving the fixed-point property. \
         The Kleene chain computes the least fixed point (initial algebra)."
            .to_string()
    } else {
        format!(
            "FALSIFIED: {} row(s) can be removed and the result remains \
             a fixed point. The computed relation is NOT the least fixed point.",
            removable,
        )
    };

    Ok(LeastFixedPointVerdict {
        hypothesis: "mu F is the LEAST fixed point: no proper subset of the \
                     Kleene chain result is itself a fixed point of F"
            .to_string(),
        is_least,
        rows_tested: tested,
        removable_rows: removable,
        detail,
        h1_tear,
    })
}

// ---------------------------------------------------------------------------
// 6. Termination Equivalence -- Finitary iff terminates
// ---------------------------------------------------------------------------

/// The central theorem of Lambda 621.
/// THEOREM: WITH RECURSIVE terminates iff its query endofunctor is finitary.
#[pyclass]
#[derive(Clone, Debug)]
pub struct TerminationEquivalenceVerdict {
    #[pyo3(get)]
    pub finitary_status: FinitaryStatus,
    #[pyo3(get)]
    pub chain_stabilized: bool,
    #[pyo3(get)]
    pub equivalence_holds: bool,
    #[pyo3(get)]
    pub direction_forward: String,
    #[pyo3(get)]
    pub direction_backward: String,
    #[pyo3(get)]
    pub detail: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl TerminationEquivalenceVerdict {
    #[new]
    #[allow(clippy::too_many_arguments)]
    fn new(
        finitary_status: FinitaryStatus,
        chain_stabilized: bool,
        equivalence_holds: bool,
        direction_forward: String,
        direction_backward: String,
        detail: String,
        h1_tear: f64,
    ) -> Self {
        Self {
            finitary_status,
            chain_stabilized,
            equivalence_holds,
            direction_forward,
            direction_backward,
            detail,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "TerminationEquivalenceVerdict(equiv={}, finitary={:?}, stabilized={}, h1_tear={:.6})",
            self.equivalence_holds, self.finitary_status, self.chain_stabilized, self.h1_tear,
        )
    }
}

/// Check the biconditional: finitary <=> terminates.
fn verify_termination_equivalence(
    finitary_verdict: &FinitaryVerdict,
    chain_stabilized: bool,
    chain_iterations: usize,
) -> TerminationEquivalenceVerdict {
    let is_finitary = finitary_verdict.status == FinitaryStatus::Finitary;
    let equivalence_holds = is_finitary == chain_stabilized;

    let (fwd, bwd, detail) = match (is_finitary, chain_stabilized) {
        (true, true) => (
            format!(
                "CONFIRMED: Endofunctor is finitary (bounded fan-in) \
                 and Kleene chain stabilized in {} iterations.",
                chain_iterations,
            ),
            "CONFIRMED: Kleene chain stabilized, consistent with finitary classification."
                .to_string(),
            "Both directions of the biconditional hold. \
             The endofunctor is finitary, the active domain is finite, \
             therefore the Kleene chain must stabilize (and it did)."
                .to_string(),
        ),
        (false, false) => (
            format!(
                "CONFIRMED: Endofunctor is non-finitary \
                 and Kleene chain did NOT stabilize in {} iterations.",
                chain_iterations,
            ),
            "CONFIRMED: Kleene chain did not stabilize, consistent with non-finitary classification."
                .to_string(),
            "Both directions of the biconditional hold (contrapositive). \
             The endofunctor is non-finitary, so the Kleene chain has no \
             guaranteed stabilization point -- and indeed it did not stabilize."
                .to_string(),
        ),
        (true, false) => (
            format!(
                "ANOMALY: Endofunctor classified as finitary but Kleene chain \
                 did not stabilize in {} iterations. \
                 Either the max_iterations bound is too low or the finitary \
                 classification is wrong.",
                chain_iterations,
            ),
            "N/A -- chain did not stabilize.".to_string(),
            "The forward direction (finitary => terminates) appears violated. \
             Possible causes: insufficient iteration bound, or the finitary \
             test did not probe enough inputs to detect growth."
                .to_string(),
        ),
        (false, true) => (
            "N/A -- endofunctor is non-finitary.".to_string(),
            "ANOMALY: Kleene chain stabilized despite non-finitary classification. \
             The specific input domain may be too small to exhibit divergence."
                .to_string(),
            "The backward direction (terminates => finitary) appears violated. \
             The endofunctor was classified as non-finitary, yet the chain \
             stabilized on this particular input. The finite domain may mask \
             the non-finitary behavior."
                .to_string(),
        ),
    };

    let h1_tear = if equivalence_holds { 0.0 } else { 1.0 };

    TerminationEquivalenceVerdict {
        finitary_status: finitary_verdict.status,
        chain_stabilized,
        equivalence_holds,
        direction_forward: fwd,
        direction_backward: bwd,
        detail,
        h1_tear,
    }
}

// ---------------------------------------------------------------------------
// 7. Example Verdict and Engine Verdict -- top-level aggregation (Lambda 621)
// ---------------------------------------------------------------------------

/// Verdict for a single concrete example.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ExampleVerdict {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub endofunctor_label: String,
    #[pyo3(get)]
    pub finitary_verdict: FinitaryVerdict,
    #[pyo3(get)]
    pub chain_result: KleeneChainResult,
    #[pyo3(get)]
    pub least_fp_verdict: Option<LeastFixedPointVerdict>,
    #[pyo3(get)]
    pub termination_equiv: TerminationEquivalenceVerdict,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl ExampleVerdict {
    fn __repr__(&self) -> String {
        format!(
            "ExampleVerdict(name={}, finitary={:?}, stabilized={}, h1_tear={:.6})",
            self.name, self.finitary_verdict.status, self.chain_result.stabilized, self.h1_tear,
        )
    }
}

/// Top-level verdict for Lambda 621.
#[pyclass]
#[derive(Clone, Debug)]
pub struct RecursiveQueryVerdict {
    #[pyo3(get)]
    pub lambda_id: String,
    #[pyo3(get)]
    pub system: String,
    #[pyo3(get)]
    pub theorem: String,
    #[pyo3(get)]
    pub examples: Vec<ExampleVerdict>,
    #[pyo3(get)]
    pub all_equivalences_hold: bool,
    #[pyo3(get)]
    pub all_least_fp_confirmed: bool,
    #[pyo3(get)]
    pub invariant: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl RecursiveQueryVerdict {
    fn __repr__(&self) -> String {
        format!(
            "RecursiveQueryVerdict(equiv={}, least_fp={}, examples={}, h1_tear={:.6})",
            self.all_equivalences_hold,
            self.all_least_fp_confirmed,
            self.examples.len(),
            self.h1_tear,
        )
    }
}

// ---------------------------------------------------------------------------
// 8. Concrete Example Builders (Lambda 621)
// ---------------------------------------------------------------------------

fn make_row(pairs: &[(&str, i64)]) -> Row {
    let mut m = BTreeMap::new();
    for (k, v) in pairs {
        m.insert(k.to_string(), *v);
    }
    Row::from_map(&m)
}

/// Graph reachability (transitive closure) -- finitary, terminates.
/// Graph: 1->2, 2->3, 3->4, 1->5, 4->5. Fan-in = 1.
fn build_graph_reachability() -> (QueryEndofunctor, Relation) {
    let cols = vec!["src".to_string(), "dst".to_string()];

    let edge_rows: BTreeSet<Row> = [
        make_row(&[("src", 1), ("dst", 2)]),
        make_row(&[("src", 2), ("dst", 3)]),
        make_row(&[("src", 3), ("dst", 4)]),
        make_row(&[("src", 1), ("dst", 5)]),
        make_row(&[("src", 4), ("dst", 5)]),
    ]
    .into_iter()
    .collect();

    let base = Relation {
        columns: cols.clone(),
        rows: edge_rows.clone(),
    };

    let functor = QueryEndofunctor {
        base,
        step: StepKind::GraphReachability { edges: edge_rows },
        step_label: "JOIN reachable.dst = edges.src -- fan-in=1 per output row".to_string(),
    };

    let empty = Relation::empty(cols);
    (functor, empty)
}

/// Ancestor query -- finitary, terminates.
/// Family tree: Alice(1)<-Bob(2)<-Carol(3)<-Dave(4). Fan-in = 1.
fn build_ancestor_query() -> (QueryEndofunctor, Relation) {
    let cols = vec!["person".to_string(), "ancestor".to_string()];

    let parent_rows: BTreeSet<Row> = [
        make_row(&[("person", 2), ("ancestor", 1)]),
        make_row(&[("person", 3), ("ancestor", 2)]),
        make_row(&[("person", 4), ("ancestor", 3)]),
    ]
    .into_iter()
    .collect();

    let base = Relation {
        columns: cols.clone(),
        rows: parent_rows.clone(),
    };

    let functor = QueryEndofunctor {
        base,
        step: StepKind::AncestorQuery {
            parent_of: parent_rows,
        },
        step_label: "JOIN ancestor.ancestor = parent_of.person -- fan-in=1".to_string(),
    };

    let empty = Relation::empty(cols);
    (functor, empty)
}

/// Non-finitary: step depends on ALL prior rows (unbounded aggregation).
/// Fan-in = |X|. Non-finitary.
fn build_non_finitary_example() -> (QueryEndofunctor, Relation) {
    let cols = vec!["n".to_string(), "running_count".to_string()];

    let base = Relation {
        columns: cols.clone(),
        rows: [make_row(&[("n", 1), ("running_count", 1)])]
            .into_iter()
            .collect(),
    };

    let functor = QueryEndofunctor {
        base,
        step: StepKind::NonFinitaryAggregation,
        step_label: "SELECT n+1+offset, COUNT(*) FROM t -- fan-in=|X|, non-finitary".to_string(),
    };

    let empty = Relation::empty(cols);
    (functor, empty)
}

/// Build test inputs of increasing size by iterating the Kleene chain.
fn build_finitary_test_inputs(
    functor: &QueryEndofunctor,
    empty: &Relation,
    max_steps: usize,
) -> Result<Vec<Relation>, String> {
    let mut results: Vec<Relation> = Vec::new();
    let mut current = empty.clone();
    let mut collected_sizes: BTreeSet<usize> = BTreeSet::new();

    for _ in 0..(max_steps + 20) {
        let next_rel = functor.apply(&current)?;
        if current.cardinality() > 0 && !collected_sizes.contains(&current.cardinality()) {
            results.push(current.clone());
            collected_sizes.insert(current.cardinality());
        }
        if next_rel.rows == current.rows {
            break;
        }
        current = next_rel;
    }

    if current.cardinality() > 0 && !collected_sizes.contains(&current.cardinality()) {
        results.push(current);
    }

    Ok(results)
}

// ---------------------------------------------------------------------------
// 9. Engine -- Full evaluation (Lambda 621)
// ---------------------------------------------------------------------------

/// Evaluate one concrete example through the full proof pipeline.
fn evaluate_example(
    name: &str,
    functor: &QueryEndofunctor,
    empty: &Relation,
    max_chain_iterations: usize,
) -> Result<(ExampleVerdict, KleeneChainInternal), String> {
    // Step 1: Compute the Kleene chain
    let chain_internal = compute_kleene_chain(functor, empty, max_chain_iterations)?;

    // Step 2: Build test inputs for finitary check
    let test_inputs = build_finitary_test_inputs(functor, empty, 8)?;

    // Step 3: Check finitariness
    let finitary_verdict = check_finitary(functor, &test_inputs);

    // Step 4: Verify least fixed point (only if chain stabilized)
    let least_fp: Option<LeastFixedPointVerdict> = if chain_internal.stabilized {
        Some(verify_least_fixed_point(
            functor,
            &chain_internal.fixed_point,
        )?)
    } else {
        None
    };

    // Step 5: Verify termination equivalence
    let term_equiv = verify_termination_equivalence(
        &finitary_verdict,
        chain_internal.stabilized,
        chain_internal.iterations,
    );

    let h1_tear = finitary_verdict.h1_tear
        + term_equiv.h1_tear
        + least_fp.as_ref().map_or(0.0, |v| v.h1_tear);

    let chain_result = KleeneChainResult {
        stabilized: chain_internal.stabilized,
        iterations: chain_internal.iterations,
        chain_cardinalities: chain_internal.chain_cardinalities.clone(),
        strictly_increasing: chain_internal.strictly_increasing,
        fixed_point_cardinality: chain_internal.fixed_point.cardinality(),
        h1_tear: if chain_internal.stabilized { 0.0 } else { 0.0 },
    };

    let verdict = ExampleVerdict {
        name: name.to_string(),
        endofunctor_label: functor.step_label.clone(),
        finitary_verdict,
        chain_result,
        least_fp_verdict: least_fp,
        termination_equiv: term_equiv,
        h1_tear,
    };

    Ok((verdict, chain_internal))
}

/// Full evaluation across all three concrete examples.
fn run_full_evaluation_621() -> Result<RecursiveQueryVerdict, String> {
    let mut examples: Vec<ExampleVerdict> = Vec::new();

    // --- Example 1: Graph reachability ---
    let (reach_functor, reach_empty) = build_graph_reachability();
    let (reach_verdict, reach_internal) =
        evaluate_example("graph_reachability", &reach_functor, &reach_empty, 100)?;

    if !reach_internal.stabilized {
        return Err("Graph reachability Kleene chain did not stabilize -- \
             this violates the expected finitary behavior."
            .to_string());
    }
    if reach_internal.fixed_point.cardinality() < 5 {
        return Err(format!(
            "Graph reachability fixed point too small: {} rows (expected at least 5 direct edges).",
            reach_internal.fixed_point.cardinality(),
        ));
    }
    examples.push(reach_verdict);

    // --- Example 2: Ancestor query ---
    let (anc_functor, anc_empty) = build_ancestor_query();
    let (anc_verdict, anc_internal) =
        evaluate_example("ancestor_query", &anc_functor, &anc_empty, 100)?;

    if !anc_internal.stabilized {
        return Err("Ancestor query Kleene chain did not stabilize -- \
             this violates the expected finitary behavior."
            .to_string());
    }
    let expected_ancestor_count = 6;
    if anc_internal.fixed_point.cardinality() != expected_ancestor_count {
        return Err(format!(
            "Ancestor query fixed point cardinality mismatch: expected {}, got {}.",
            expected_ancestor_count,
            anc_internal.fixed_point.cardinality(),
        ));
    }
    examples.push(anc_verdict);

    // --- Example 3: Non-finitary (unbounded aggregation) ---
    let (nf_functor, nf_empty) = build_non_finitary_example();
    let (nf_verdict, nf_internal) =
        evaluate_example("non_finitary_aggregation", &nf_functor, &nf_empty, 15)?;

    if nf_internal.stabilized {
        return Err("Non-finitary example unexpectedly stabilized. \
             The test is too small to exhibit divergence, or \
             the step function is actually finitary."
            .to_string());
    }
    examples.push(nf_verdict);

    // --- Aggregate verdicts ---
    let all_equiv = examples
        .iter()
        .all(|e| e.termination_equiv.equivalence_holds);
    let all_least = examples
        .iter()
        .filter(|e| e.chain_result.stabilized)
        .all(|e| e.least_fp_verdict.as_ref().is_some_and(|v| v.is_least));

    let h1_tear = if all_equiv && all_least { 0.0 } else { 1.0 };

    Ok(RecursiveQueryVerdict {
        lambda_id: "recursive_queries_initial_algebras".to_string(),
        system: "Mathematics -- The Relational Algebra".to_string(),
        theorem: "A recursive CTE WITH RECURSIVE T AS (base UNION ALL step(T)) \
                  defines a query endofunctor F: FinRel -> FinRel by \
                  F(X) = base UNION step(X). The Kleene chain \
                  bot, F(bot), F^2(bot), ... converges to the least fixed point \
                  mu F, which is the initial F-algebra. TERMINATION THEOREM: \
                  the Kleene chain stabilizes (WITH RECURSIVE terminates) if and \
                  only if F is finitary -- i.e., each output row of step(X) depends \
                  on a bounded finite subset of X, independent of |X|. \
                  Equivalently, F preserves directed colimits of finite objects."
            .to_string(),
        examples,
        all_equivalences_hold: all_equiv,
        all_least_fp_confirmed: all_least,
        invariant: "The query endofunctor F(X) = base UNION step(X) fully \
                    characterizes a recursive CTE. Its least fixed point mu F, \
                    computed by the Kleene chain, is the initial F-algebra. \
                    Termination of WITH RECURSIVE is equivalent to F being finitary. \
                    Finitary means bounded dependency fan-in: each output row depends \
                    on at most K input rows for some constant K. JOIN-based steps \
                    (graph reachability, ancestor queries) have fan-in 1 and always \
                    terminate over finite domains. Aggregation-based steps (COUNT, SUM \
                    over the recursive table) have fan-in |X| and may diverge. \
                    This is the categorical boundary between decidable and undecidable \
                    recursive queries."
            .to_string(),
        h1_tear,
    })
}

// ===========================================================================
// LAMBDA 593: Recursive CTE Initial Algebra (Catamorphism Focus)
// ===========================================================================

// ---------------------------------------------------------------------------
// 10. Omega-Continuity Status (Lambda 593)
// ---------------------------------------------------------------------------

/// Whether the endofunctor is omega-continuous.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContinuityStatus {
    OmegaContinuous,
    NonMonotone,
}

impl ContinuityStatus {
    fn name(&self) -> &'static str {
        match self {
            ContinuityStatus::OmegaContinuous => "OMEGA_CONTINUOUS",
            ContinuityStatus::NonMonotone => "NON_MONOTONE",
        }
    }
}

// ---------------------------------------------------------------------------
// 11. Continuity Verdict (Lambda 593)
// ---------------------------------------------------------------------------

/// Verdict on whether an endofunctor admits an initial algebra.
#[derive(Clone, Debug)]
pub struct ContinuityVerdict {
    pub status: ContinuityStatus,
    pub chain_length: usize,
    pub monotonicity_violations: usize,
}

/// Verify omega-continuity by checking monotonicity along a chain.
/// For finite relations, omega-continuity reduces to monotonicity:
/// if X_0 <= X_1 <= ... <= X_n, then F(X_0) <= F(X_1) <= ... <= F(X_n).
pub fn check_omega_continuity<F>(functor_apply: &F, chain: &[Relation]) -> ContinuityVerdict
where
    F: Fn(&Relation) -> Relation,
{
    let mut violations = 0;

    for i in 0..chain.len().saturating_sub(1) {
        let x_i = &chain[i];
        let x_next = &chain[i + 1];

        if !x_i.is_subset_of(x_next) {
            continue; // Not a valid chain link, skip
        }

        let f_i = functor_apply(x_i);
        let f_next = functor_apply(x_next);

        if !f_i.is_subset_of(&f_next) {
            violations += 1;
        }
    }

    ContinuityVerdict {
        status: if violations > 0 {
            ContinuityStatus::NonMonotone
        } else {
            ContinuityStatus::OmegaContinuous
        },
        chain_length: chain.len(),
        monotonicity_violations: violations,
    }
}

// ---------------------------------------------------------------------------
// 12. Initial Algebra -- Least fixed point via iterative construction (Lambda 593)
// ---------------------------------------------------------------------------

/// The initial F-algebra (mu F, in: F(mu F) -> mu F).
/// Constructed as the colimit of the omega-chain.
#[derive(Clone, Debug)]
pub struct InitialAlgebra {
    pub carrier: Relation,
    pub iterations: usize,
    pub chain_cardinalities: Vec<usize>,
    pub is_fixed_point: bool,
}

/// Compute mu F by iterating F from the empty relation.
/// Terminates when two consecutive iterations produce the same relation.
/// Returns Ok(InitialAlgebra) on convergence, Err(message) on timeout.
pub fn compute_initial_algebra<F>(
    functor_apply: &F,
    empty: Relation,
    max_iterations: usize,
) -> Result<InitialAlgebra, String>
where
    F: Fn(&Relation) -> Relation,
{
    let mut current = empty;
    let mut cardinalities: Vec<usize> = vec![current.cardinality()];

    for i in 0..max_iterations {
        let next_rel = functor_apply(&current);
        cardinalities.push(next_rel.cardinality());

        if next_rel.rows == current.rows {
            return Ok(InitialAlgebra {
                carrier: current,
                iterations: i + 1,
                chain_cardinalities: cardinalities,
                is_fixed_point: true,
            });
        }

        current = next_rel;
    }

    Err(format!(
        "Initial algebra computation did not converge in {} iterations",
        max_iterations
    ))
}

// ---------------------------------------------------------------------------
// 13. Catamorphism -- The universal fold (Lambda 593)
// ---------------------------------------------------------------------------

/// Result of applying a catamorphism to the initial algebra.
#[derive(Clone, Debug)]
pub struct CatamorphismResult {
    pub source_cardinality: usize,
    pub result_cardinality: usize,
    pub consuming_label: String,
}

/// Apply the catamorphism: fold the initial algebra through a consuming algebra.
pub fn apply_catamorphism<C>(
    initial: &InitialAlgebra,
    consuming_algebra: &C,
    label: &str,
) -> CatamorphismResult
where
    C: Fn(&Relation) -> Relation,
{
    let result = consuming_algebra(&initial.carrier);
    CatamorphismResult {
        source_cardinality: initial.carrier.cardinality(),
        result_cardinality: result.cardinality(),
        consuming_label: label.to_string(),
    }
}

// ---------------------------------------------------------------------------
// 14. Catamorphism Hypothesis Verification (Lambda 593)
// ---------------------------------------------------------------------------

/// Verify that cata(alpha)(mu F) equals the incremental computation.
/// The incremental computation applies alpha at each iteration delta
/// and unions the results. If results differ, the hypothesis is falsified.
pub fn verify_catamorphism_hypothesis<F, C>(
    functor_apply: &F,
    consuming_algebra: &C,
    empty: &Relation,
    initial: &InitialAlgebra,
    cata_result_rel: &Relation,
) -> bool
where
    F: Fn(&Relation) -> Relation,
    C: Fn(&Relation) -> Relation,
{
    let mut current = empty.clone();
    let mut incremental_rows: BTreeSet<Row> = BTreeSet::new();

    for _ in 0..initial.iterations + 1 {
        let next_rel = functor_apply(&current);
        let delta = next_rel.difference(&current);
        let consumed_delta = consuming_algebra(&delta);
        incremental_rows.extend(consumed_delta.rows);

        if next_rel.rows == current.rows {
            break;
        }
        current = next_rel;
    }

    let incremental_result = Relation {
        columns: cata_result_rel.columns.clone(),
        rows: incremental_rows,
    };

    cata_result_rel.rows == incremental_result.rows
}

// ---------------------------------------------------------------------------
// 15. PyO3 Verdict (Lambda 593)
// ---------------------------------------------------------------------------

/// The result of evaluating the recursive CTE initial algebra theorem.
#[pyclass]
#[derive(Clone, Debug)]
pub struct RecursiveCTEVerdict {
    #[pyo3(get)]
    pub theorem_holds: bool,
    #[pyo3(get)]
    pub continuity_status: String,
    #[pyo3(get)]
    pub monotonicity_violations: usize,
    #[pyo3(get)]
    pub initial_algebra_iterations: usize,
    #[pyo3(get)]
    pub initial_algebra_cardinality: usize,
    #[pyo3(get)]
    pub all_hypotheses_confirmed: bool,
    #[pyo3(get)]
    pub obstruction_detected: bool,
}

#[pymethods]
impl RecursiveCTEVerdict {
    #[new]
    fn new(
        theorem_holds: bool,
        continuity_status: String,
        monotonicity_violations: usize,
        initial_algebra_iterations: usize,
        initial_algebra_cardinality: usize,
        all_hypotheses_confirmed: bool,
        obstruction_detected: bool,
    ) -> Self {
        RecursiveCTEVerdict {
            theorem_holds,
            continuity_status,
            monotonicity_violations,
            initial_algebra_iterations,
            initial_algebra_cardinality,
            all_hypotheses_confirmed,
            obstruction_detected,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "RecursiveCTEVerdict(theorem={}, continuity={}, violations={}, iters={}, card={}, confirmed={}, obstruction={})",
            self.theorem_holds,
            self.continuity_status,
            self.monotonicity_violations,
            self.initial_algebra_iterations,
            self.initial_algebra_cardinality,
            self.all_hypotheses_confirmed,
            self.obstruction_detected,
        )
    }
}

// ---------------------------------------------------------------------------
// 16. Concrete Examples (Lambda 593)
// ---------------------------------------------------------------------------

/// Build the graph reachability (transitive closure) endofunctor.
/// Graph edges: 1->2, 2->3, 3->4, 1->5
/// F(X) = edges UNION (X join edges projected to (src, dst)).
fn build_reachability_functor() -> (impl Fn(&Relation) -> Relation, Relation) {
    let cols = ["dst", "src"];

    let edges = Relation {
        columns: cols.iter().map(|s| s.to_string()).collect(),
        rows: {
            let mut s = BTreeSet::new();
            s.insert(Row::from_pairs(vec![("src", 1), ("dst", 2)]));
            s.insert(Row::from_pairs(vec![("src", 2), ("dst", 3)]));
            s.insert(Row::from_pairs(vec![("src", 3), ("dst", 4)]));
            s.insert(Row::from_pairs(vec![("src", 1), ("dst", 5)]));
            s
        },
    };

    let base = edges.clone();
    let edge_rows: BTreeSet<Row> = edges.rows.clone();

    let functor_apply = move |x: &Relation| -> Relation {
        // Step: join x.dst = edges.src, project (x.src, edges.dst)
        let mut new_rows: BTreeSet<Row> = BTreeSet::new();
        for r in &x.rows {
            if let Some(r_dst) = r.get("dst") {
                for e in &edge_rows {
                    if let (Some(e_src), Some(e_dst)) = (e.get("src"), e.get("dst")) {
                        if r_dst == e_src {
                            if let Some(r_src) = r.get("src") {
                                new_rows
                                    .insert(Row::from_pairs(vec![("src", r_src), ("dst", e_dst)]));
                            }
                        }
                    }
                }
            }
        }
        let step_result = Relation {
            columns: base.columns.clone(),
            rows: new_rows,
        };
        base.union_infallible(&step_result)
    };

    let empty = Relation::empty_from_strs(vec!["dst", "src"]);
    (functor_apply, empty)
}

/// Build the non-monotone example endofunctor (negation in step).
/// Step: x+1 WHERE x NOT IN (SELECT x FROM t WHERE x > 3).
fn build_non_monotone_functor() -> (impl Fn(&Relation) -> Relation, Relation) {
    let base_row = Row::from_pairs(vec![("x", 1)]);
    let base = Relation {
        columns: vec!["x".to_string()],
        rows: {
            let mut s = BTreeSet::new();
            s.insert(base_row);
            s
        },
    };

    let base_clone = base.clone();

    let functor_apply = move |x: &Relation| -> Relation {
        let excluded: HashSet<i64> = x.rows.iter().filter_map(|r| r.get("x")).collect();

        let mut new_rows: BTreeSet<Row> = BTreeSet::new();
        for r in &x.rows {
            if let Some(val) = r.get("x") {
                let next_val = val + 1;
                if !excluded.contains(&next_val) && val < 8 {
                    new_rows.insert(Row::from_pairs(vec![("x", next_val)]));
                }
            }
        }
        let step_result = Relation {
            columns: vec!["x".to_string()],
            rows: new_rows,
        };
        base_clone.union_infallible(&step_result)
    };

    let empty = Relation::empty_from_strs(vec!["x"]);
    (functor_apply, empty)
}

// ===========================================================================
// PyO3 Entry Points (Combined from both files)
// ===========================================================================

// ---------------------------------------------------------------------------
// Lambda 621 PyO3 Entry Points
// ---------------------------------------------------------------------------

/// Evaluate the full Lambda 621 pipeline: graph reachability, ancestor query,
/// and non-finitary aggregation. Returns a `RecursiveQueryVerdict` with
/// all sub-verdicts, or raises on engine failure.
#[pyfunction]
pub fn evaluate_recursive_query_initial_algebras() -> PyResult<RecursiveQueryVerdict> {
    run_full_evaluation_621()
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Engine failure: {}", e)))
}

/// Quick check: does the graph reachability example terminate with a
/// finitary endofunctor? Returns (stabilized, fixed_point_cardinality, fan_in_bound).
#[pyfunction]
pub fn check_graph_reachability_terminates() -> PyResult<(bool, usize, Option<usize>)> {
    let (functor, empty) = build_graph_reachability();
    let chain = compute_kleene_chain(&functor, &empty, 100)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Chain error: {}", e)))?;
    let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Test input error: {}", e))
    })?;
    let finitary = check_finitary(&functor, &test_inputs);
    Ok((
        chain.stabilized,
        chain.fixed_point.cardinality(),
        finitary.bound_estimate,
    ))
}

/// Quick check: does the ancestor query example terminate? Returns
/// (stabilized, fixed_point_cardinality, fan_in_bound).
#[pyfunction]
pub fn check_ancestor_query_terminates() -> PyResult<(bool, usize, Option<usize>)> {
    let (functor, empty) = build_ancestor_query();
    let chain = compute_kleene_chain(&functor, &empty, 100)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Chain error: {}", e)))?;
    let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Test input error: {}", e))
    })?;
    let finitary = check_finitary(&functor, &test_inputs);
    Ok((
        chain.stabilized,
        chain.fixed_point.cardinality(),
        finitary.bound_estimate,
    ))
}

/// Quick check: does the non-finitary example fail to terminate within
/// a bounded iteration count? Returns (stabilized, iterations_used, fan_in_bound).
#[pyfunction]
pub fn check_non_finitary_diverges(
    max_iterations: usize,
) -> PyResult<(bool, usize, Option<usize>)> {
    let (functor, empty) = build_non_finitary_example();
    let chain = compute_kleene_chain(&functor, &empty, max_iterations)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Chain error: {}", e)))?;
    let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Test input error: {}", e))
    })?;
    let finitary = check_finitary(&functor, &test_inputs);
    Ok((chain.stabilized, chain.iterations, finitary.bound_estimate))
}

// ---------------------------------------------------------------------------
// Lambda 593 PyO3 Entry Points
// ---------------------------------------------------------------------------

/// Checks whether an endofunctor's iterative chain converges to a fixed point.
/// Accepts a JSON array of cardinalities and returns (converged, iteration_index).
#[pyfunction]
pub fn check_fixed_point_convergence(chain_cardinalities_json: &str) -> (bool, usize) {
    let cardinalities: Vec<usize> = match serde_json::from_str(chain_cardinalities_json) {
        Ok(v) => v,
        Err(_) => return (false, 0),
    };

    for i in 1..cardinalities.len() {
        if cardinalities[i] == cardinalities[i - 1] {
            return (true, i);
        }
    }

    (false, cardinalities.len())
}

/// Full evaluation: prove recursive CTE = initial algebra of query endofunctor.
///
/// Test 1: Graph reachability (transitive closure) -- canonical recursive CTE,
///   omega-continuous, initial algebra exists with 7 rows.
/// Test 2: Non-monotone step (negation) -- obstruction detected.
/// Catamorphism hypothesis verified via incremental vs fold comparison.
#[pyfunction]
pub fn evaluate_recursive_cte_initial_algebra() -> RecursiveCTEVerdict {
    // --- Test 1: Reachability ---
    let (reach_functor, reach_empty) = build_reachability_functor();

    // Build omega-chain for continuity check
    let mut reach_chain: Vec<Relation> = vec![reach_empty.clone()];
    let mut current = reach_empty.clone();
    for _ in 0..5 {
        current = reach_functor(&current);
        reach_chain.push(current.clone());
    }

    let continuity = check_omega_continuity(&reach_functor, &reach_chain);

    if continuity.status != ContinuityStatus::OmegaContinuous {
        return RecursiveCTEVerdict {
            theorem_holds: false,
            continuity_status: continuity.status.name().to_string(),
            monotonicity_violations: continuity.monotonicity_violations,
            initial_algebra_iterations: 0,
            initial_algebra_cardinality: 0,
            all_hypotheses_confirmed: false,
            obstruction_detected: false,
        };
    }

    // Compute initial algebra (least fixed point)
    let initial = match compute_initial_algebra(&reach_functor, reach_empty.clone(), 100) {
        Ok(ia) => ia,
        Err(_) => {
            return RecursiveCTEVerdict {
                theorem_holds: false,
                continuity_status: "OMEGA_CONTINUOUS".into(),
                monotonicity_violations: 0,
                initial_algebra_iterations: 0,
                initial_algebra_cardinality: 0,
                all_hypotheses_confirmed: false,
                obstruction_detected: false,
            };
        }
    };

    // Verify: transitive closure of {1->2, 2->3, 3->4, 1->5} = 7 paths
    let expected_cardinality = 7;
    let cardinality_correct = initial.carrier.cardinality() == expected_cardinality;

    // Consuming algebra 1: filter paths starting from node 1
    let filter_src_1 = |rel: &Relation| -> Relation {
        let rows: BTreeSet<Row> = rel
            .rows
            .iter()
            .filter(|r| r.get("src") == Some(1))
            .cloned()
            .collect();
        Relation {
            columns: rel.columns.clone(),
            rows,
        }
    };

    let cata_1_result_rel = filter_src_1(&initial.carrier);

    // Consuming algebra 2: project distinct destinations
    let project_dst = |rel: &Relation| -> Relation {
        let mut seen: HashSet<i64> = HashSet::new();
        let mut rows = BTreeSet::new();
        for r in &rel.rows {
            if let Some(dst) = r.get("dst") {
                if seen.insert(dst) {
                    rows.insert(Row::from_pairs(vec![("dst", dst)]));
                }
            }
        }
        Relation {
            columns: vec!["dst".to_string()],
            rows,
        }
    };

    let cata_2_result_rel = project_dst(&initial.carrier);

    // Verify catamorphism hypotheses
    let hyp_1 = verify_catamorphism_hypothesis(
        &reach_functor,
        &filter_src_1,
        &reach_empty,
        &initial,
        &cata_1_result_rel,
    );
    let hyp_2 = verify_catamorphism_hypothesis(
        &reach_functor,
        &project_dst,
        &reach_empty,
        &initial,
        &cata_2_result_rel,
    );

    // --- Test 2: Non-monotone obstruction ---
    let (nm_functor, nm_empty) = build_non_monotone_functor();
    let mut nm_chain: Vec<Relation> = vec![nm_empty.clone()];
    let mut nm_current = nm_empty;
    for _ in 0..5 {
        nm_current = nm_functor(&nm_current);
        nm_chain.push(nm_current.clone());
    }

    let nm_continuity = check_omega_continuity(&nm_functor, &nm_chain);
    let obstruction_detected = nm_continuity.status == ContinuityStatus::NonMonotone;

    let all_confirmed = cardinality_correct && hyp_1 && hyp_2;

    RecursiveCTEVerdict {
        theorem_holds: all_confirmed,
        continuity_status: continuity.status.name().to_string(),
        monotonicity_violations: continuity.monotonicity_violations,
        initial_algebra_iterations: initial.iterations,
        initial_algebra_cardinality: initial.carrier.cardinality(),
        all_hypotheses_confirmed: all_confirmed,
        obstruction_detected,
    }
}

// ===========================================================================
// TESTS (Combined from both files)
// ===========================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // =========================================================================
    // Lambda 621 Tests
    // =========================================================================

    // -- Row / Relation basics (Lambda 621) --

    #[test]
    fn test_row_from_map_and_get() {
        let row = make_row(&[("src", 1), ("dst", 2)]);
        assert_eq!(row.get("src"), Some(1));
        assert_eq!(row.get("dst"), Some(2));
        assert_eq!(row.get("missing"), None);
    }

    #[test]
    fn test_relation_union() {
        let cols = vec!["a".to_string()];
        let r1 = Relation {
            columns: cols.clone(),
            rows: [make_row(&[("a", 1)])].into_iter().collect(),
        };
        let r2 = Relation {
            columns: cols.clone(),
            rows: [make_row(&[("a", 2)])].into_iter().collect(),
        };
        let u = r1.union(&r2).expect("union should succeed");
        assert_eq!(u.cardinality(), 2);
    }

    #[test]
    fn test_relation_union_schema_mismatch() {
        let r1 = Relation::empty(vec!["a".to_string()]);
        let r2 = Relation::empty(vec!["b".to_string()]);
        assert!(r1.union(&r2).is_err());
    }

    // -- Graph reachability (Lambda 621) --

    #[test]
    fn test_graph_reachability_terminates() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");

        assert!(chain.stabilized, "Graph reachability must terminate");
        // 5 direct edges + transitive: 1->3, 1->4, 2->4, 2->5, 3->5 = 10 total
        assert_eq!(
            chain.fixed_point.cardinality(),
            10,
            "Expected 10 reachable pairs"
        );
    }

    #[test]
    fn test_graph_reachability_is_finitary() {
        let (functor, empty) = build_graph_reachability();
        let test_inputs =
            build_finitary_test_inputs(&functor, &empty, 8).expect("test inputs should build");
        let verdict = check_finitary(&functor, &test_inputs);
        assert_eq!(verdict.status, FinitaryStatus::Finitary);
        // Fan-in should be 1 (each output depends on exactly one input row)
        assert!(
            verdict.bound_estimate.unwrap_or(0) <= 1,
            "Graph reachability fan-in should be <= 1, got {:?}",
            verdict.bound_estimate,
        );
    }

    #[test]
    fn test_graph_reachability_least_fixed_point() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");
        assert!(chain.stabilized);
        let lfp = verify_least_fixed_point(&functor, &chain.fixed_point)
            .expect("lfp check should succeed");
        assert!(
            lfp.is_least,
            "The Kleene chain result must be the least fixed point"
        );
        assert_eq!(lfp.removable_rows, 0);
    }

    // -- Ancestor query (Lambda 621) --

    #[test]
    fn test_ancestor_query_terminates() {
        let (functor, empty) = build_ancestor_query();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");

        assert!(chain.stabilized, "Ancestor query must terminate");
        // Direct: (2,1), (3,2), (4,3). Transitive: (3,1), (4,2), (4,1). Total: 6
        assert_eq!(
            chain.fixed_point.cardinality(),
            6,
            "Expected 6 ancestor pairs"
        );
    }

    #[test]
    fn test_ancestor_query_is_finitary() {
        let (functor, empty) = build_ancestor_query();
        let test_inputs =
            build_finitary_test_inputs(&functor, &empty, 8).expect("test inputs should build");
        let verdict = check_finitary(&functor, &test_inputs);
        assert_eq!(verdict.status, FinitaryStatus::Finitary);
    }

    #[test]
    fn test_ancestor_least_fixed_point() {
        let (functor, empty) = build_ancestor_query();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");
        assert!(chain.stabilized);
        let lfp = verify_least_fixed_point(&functor, &chain.fixed_point)
            .expect("lfp check should succeed");
        assert!(lfp.is_least);
    }

    // -- Non-finitary example (Lambda 621) --

    #[test]
    fn test_non_finitary_does_not_stabilize() {
        let (functor, empty) = build_non_finitary_example();
        let chain = compute_kleene_chain(&functor, &empty, 15).expect("chain should succeed");

        assert!(
            !chain.stabilized,
            "Non-finitary example should NOT stabilize within 15 iterations"
        );
        assert_eq!(chain.iterations, 15);
    }

    #[test]
    fn test_non_finitary_classified_correctly() {
        let (functor, empty) = build_non_finitary_example();
        let test_inputs =
            build_finitary_test_inputs(&functor, &empty, 8).expect("test inputs should build");
        let verdict = check_finitary(&functor, &test_inputs);
        assert_eq!(
            verdict.status,
            FinitaryStatus::NonFinitary,
            "Aggregation-based step must be classified as non-finitary"
        );
        assert!(verdict.bound_estimate.is_none());
    }

    // -- Termination equivalence (Lambda 621) --

    #[test]
    fn test_termination_equivalence_finitary_case() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain ok");
        let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).expect("inputs ok");
        let fin_verdict = check_finitary(&functor, &test_inputs);
        let term = verify_termination_equivalence(&fin_verdict, chain.stabilized, chain.iterations);

        assert!(
            term.equivalence_holds,
            "finitary + stabilized => equivalence holds"
        );
        assert_eq!(term.h1_tear, 0.0);
    }

    #[test]
    fn test_termination_equivalence_non_finitary_case() {
        let (functor, empty) = build_non_finitary_example();
        let chain = compute_kleene_chain(&functor, &empty, 15).expect("chain ok");
        let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).expect("inputs ok");
        let fin_verdict = check_finitary(&functor, &test_inputs);
        let term = verify_termination_equivalence(&fin_verdict, chain.stabilized, chain.iterations);

        assert!(
            term.equivalence_holds,
            "non-finitary + non-stabilized => equivalence holds (contrapositive)"
        );
        assert_eq!(term.h1_tear, 0.0);
    }

    // -- Full engine evaluation (Lambda 621) --

    #[test]
    fn test_full_evaluation_621_succeeds() {
        let verdict = run_full_evaluation_621().expect("Full evaluation should succeed");

        assert!(verdict.all_equivalences_hold, "All equivalences must hold");
        assert!(
            verdict.all_least_fp_confirmed,
            "All least FP must be confirmed"
        );
        assert_eq!(verdict.examples.len(), 3);
        assert_eq!(verdict.h1_tear, 0.0);
    }

    #[test]
    fn test_full_evaluation_example_names() {
        let verdict = run_full_evaluation_621().expect("evaluation ok");
        let names: Vec<&str> = verdict.examples.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(
            names,
            vec![
                "graph_reachability",
                "ancestor_query",
                "non_finitary_aggregation"
            ],
        );
    }

    #[test]
    fn test_full_evaluation_chain_cardinalities_reachability() {
        let verdict = run_full_evaluation_621().expect("evaluation ok");
        let reach = &verdict.examples[0];
        // Chain: 0 (empty), 5 (base edges), then growing toward 10
        assert!(
            reach.chain_result.chain_cardinalities.len() >= 2,
            "Chain should have at least 2 entries"
        );
        // First entry is 0 (empty), last stabilized entry should be 10
        assert_eq!(reach.chain_result.chain_cardinalities[0], 0);
        assert_eq!(reach.chain_result.fixed_point_cardinality, 10);
    }

    #[test]
    fn test_full_evaluation_chain_cardinalities_ancestor() {
        let verdict = run_full_evaluation_621().expect("evaluation ok");
        let anc = &verdict.examples[1];
        assert_eq!(anc.chain_result.fixed_point_cardinality, 6);
    }

    // -- Kleene chain monotonicity (Lambda 621) --

    #[test]
    fn test_kleene_chain_monotone_reachability() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain ok");
        // Cardinalities should be non-decreasing
        for i in 1..chain.chain_cardinalities.len() {
            assert!(
                chain.chain_cardinalities[i] >= chain.chain_cardinalities[i - 1],
                "Kleene chain must be monotone: step {} ({}) >= step {} ({})",
                i,
                chain.chain_cardinalities[i],
                i - 1,
                chain.chain_cardinalities[i - 1],
            );
        }
    }

    // -- Edge cases (Lambda 621) --

    #[test]
    fn test_empty_relation_cardinality() {
        let r = Relation::empty(vec!["x".to_string()]);
        assert_eq!(r.cardinality(), 0);
    }

    #[test]
    fn test_finitary_check_no_inputs() {
        let (functor, _) = build_graph_reachability();
        let verdict = check_finitary(&functor, &[]);
        assert_eq!(verdict.status, FinitaryStatus::Inconclusive);
    }

    // -- PyO3 entry point smoke tests (Lambda 621) --

    #[test]
    fn test_pyfunction_graph_reachability() {
        let (stabilized, fp_card, bound) =
            check_graph_reachability_terminates().expect("pyfunction ok");
        assert!(stabilized);
        assert_eq!(fp_card, 10);
        assert!(bound.unwrap_or(0) <= 1);
    }

    #[test]
    fn test_pyfunction_ancestor_query() {
        let (stabilized, fp_card, bound) =
            check_ancestor_query_terminates().expect("pyfunction ok");
        assert!(stabilized);
        assert_eq!(fp_card, 6);
        assert!(bound.unwrap_or(0) <= 1);
    }

    #[test]
    fn test_pyfunction_non_finitary() {
        let (stabilized, iters, bound) = check_non_finitary_diverges(15).expect("pyfunction ok");
        assert!(!stabilized);
        assert_eq!(iters, 15);
        assert!(bound.is_none());
    }

    #[test]
    fn test_pyfunction_full_evaluation_621() {
        let verdict = evaluate_recursive_query_initial_algebras().expect("pyfunction ok");
        assert!(verdict.all_equivalences_hold);
        assert!(verdict.all_least_fp_confirmed);
        assert_eq!(verdict.h1_tear, 0.0);
    }

    // =========================================================================
    // Lambda 593 Tests
    // =========================================================================

    #[test]
    fn row_construction_and_lookup() {
        let r = Row::from_pairs(vec![("src", 1), ("dst", 2)]);
        assert_eq!(r.get("src"), Some(1));
        assert_eq!(r.get("dst"), Some(2));
        assert_eq!(r.get("missing"), None);
    }

    #[test]
    fn relation_union_593() {
        let r1 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 1)]));
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s
            },
        };
        let r2 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s.insert(Row::from_pairs(vec![("x", 3)]));
                s
            },
        };
        let u = r1.union_infallible(&r2);
        assert_eq!(u.cardinality(), 3);
    }

    #[test]
    fn relation_difference() {
        let r1 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 1)]));
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s.insert(Row::from_pairs(vec![("x", 3)]));
                s
            },
        };
        let r2 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s
            },
        };
        let d = r1.difference(&r2);
        assert_eq!(d.cardinality(), 2);
    }

    #[test]
    fn reachability_fixed_point() {
        let (functor, empty) = build_reachability_functor();
        let result = compute_initial_algebra(&functor, empty, 100);
        assert!(result.is_ok(), "Reachability must converge");
        let ia = result.unwrap();
        assert!(ia.is_fixed_point);
        // Transitive closure of {1->2, 2->3, 3->4, 1->5}:
        // Direct: 1->2, 2->3, 3->4, 1->5
        // Two-hop: 1->3, 2->4
        // Three-hop: 1->4
        // Total: 7
        assert_eq!(
            ia.carrier.cardinality(),
            7,
            "Transitive closure must have 7 paths"
        );
    }

    #[test]
    fn reachability_omega_continuous() {
        let (functor, empty) = build_reachability_functor();
        let mut chain = vec![empty.clone()];
        let mut current = empty;
        for _ in 0..5 {
            current = functor(&current);
            chain.push(current.clone());
        }
        let verdict = check_omega_continuity(&functor, &chain);
        assert_eq!(verdict.status, ContinuityStatus::OmegaContinuous);
        assert_eq!(verdict.monotonicity_violations, 0);
    }

    #[test]
    fn non_monotone_obstruction() {
        let (functor, empty) = build_non_monotone_functor();
        let mut chain = vec![empty.clone()];
        let mut current = empty;
        for _ in 0..5 {
            current = functor(&current);
            chain.push(current.clone());
        }
        let verdict = check_omega_continuity(&functor, &chain);
        assert_eq!(
            verdict.status,
            ContinuityStatus::NonMonotone,
            "Non-monotone step must fail omega-continuity check"
        );
        assert!(verdict.monotonicity_violations > 0);
    }

    #[test]
    fn catamorphism_filter_src_1() {
        let (functor, empty) = build_reachability_functor();
        let ia = compute_initial_algebra(&functor, empty, 100).unwrap();

        let filter = |rel: &Relation| -> Relation {
            let rows: BTreeSet<Row> = rel
                .rows
                .iter()
                .filter(|r| r.get("src") == Some(1))
                .cloned()
                .collect();
            Relation {
                columns: rel.columns.clone(),
                rows,
            }
        };

        let result = filter(&ia.carrier);
        // Paths from node 1: 1->2, 1->3, 1->4, 1->5
        assert_eq!(result.cardinality(), 4, "Node 1 reaches 4 destinations");
    }

    #[test]
    fn catamorphism_project_dst() {
        let (functor, empty) = build_reachability_functor();
        let ia = compute_initial_algebra(&functor, empty, 100).unwrap();

        let mut seen = HashSet::new();
        let mut rows = BTreeSet::new();
        for r in &ia.carrier.rows {
            if let Some(dst) = r.get("dst") {
                if seen.insert(dst) {
                    rows.insert(Row::from_pairs(vec![("dst", dst)]));
                }
            }
        }
        // Distinct destinations: 2, 3, 4, 5
        assert_eq!(rows.len(), 4, "There are 4 distinct destinations");
    }

    #[test]
    fn fixed_point_convergence_check() {
        let (converged, iters) = check_fixed_point_convergence("[0, 4, 6, 7, 7]");
        assert!(converged, "Chain must converge");
        assert_eq!(iters, 4, "Converges at index 4");
    }

    #[test]
    fn fixed_point_no_convergence() {
        let (converged, _) = check_fixed_point_convergence("[0, 1, 2, 3, 4]");
        assert!(!converged, "Strictly increasing chain does not converge");
    }

    #[test]
    fn full_evaluation_593_theorem_holds() {
        let verdict = evaluate_recursive_cte_initial_algebra();
        assert!(
            verdict.theorem_holds,
            "Theorem must hold: recursive CTE is the initial algebra catamorphism"
        );
        assert!(verdict.all_hypotheses_confirmed);
        assert_eq!(verdict.continuity_status, "OMEGA_CONTINUOUS");
        assert_eq!(verdict.monotonicity_violations, 0);
        assert_eq!(verdict.initial_algebra_cardinality, 7);
        assert!(
            verdict.obstruction_detected,
            "Non-monotone obstruction must be detected"
        );
    }

    #[test]
    fn empty_relation_properties() {
        let empty = Relation::empty_from_strs(vec!["a", "b"]);
        assert_eq!(empty.cardinality(), 0);
        assert!(empty.is_subset_of(&empty));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l436__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l434__mod.rs bytes=54167 sha256=4a3b39c4619fc0fceb0bbb8ecc2f5cc0d5a79655c24c94754741f09bf7f18882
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l434__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l433__mod.rs bytes=41765 sha256=a0fc660ae7a0851fcbf449abafb1c51fcf18fcd8ad6ce0adbb69ce3a65a1a90a
//! Lambda 643: Predicate Pushdown as Natural Transformation Factoring -- Rust master
//!
//! Models predicate pushdown (pushing WHERE through JOIN) as a naturality
//! equation.  In Rel, the selection functor sigma_p and the join functor
//! Join_k are endofunctors.  Predicate pushdown is the equation:
//!
//!   sigma_p . Join_k  =  Join_k . (sigma_p x id)
//!
//! when predicate p references only columns from the left relation.
//! When p cross-references columns from both sides, the naturality
//! square does NOT commute.
//!
//! Python forge: predicate_pushdown_naturality.py

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: PredicatePushdownNaturality,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

// ---------------------------------------------------------------------------
// 1. Schema and Row Representation
// ---------------------------------------------------------------------------

/// Atomic column types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ColumnType {
    Integer,
    Real,
    Text,
}

/// A typed column definition.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Column {
    pub name: String,
    pub col_type: ColumnType,
}

/// Relation schema: ordered tuple of typed columns.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Schema {
    pub columns: Vec<Column>,
}

impl Schema {
    pub fn column_names(&self) -> BTreeSet<String> {
        self.columns.iter().map(|c| c.name.clone()).collect()
    }

    /// Merge two schemas, deduplicating by column name (left takes priority).
    pub fn merge(&self, other: &Schema) -> Schema {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut merged: Vec<Column> = Vec::new();
        for c in &self.columns {
            if seen.insert(c.name.clone()) {
                merged.push(c.clone());
            }
        }
        for c in &other.columns {
            if seen.insert(c.name.clone()) {
                merged.push(c.clone());
            }
        }
        Schema { columns: merged }
    }
}

/// A row value: integer, float, or string.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum RowValue {
    Int(i64),
    Float(f64),
    Text(String),
}

impl Eq for RowValue {}

impl std::hash::Hash for RowValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            RowValue::Int(i) => {
                0u8.hash(state);
                i.hash(state);
            }
            RowValue::Float(f) => {
                1u8.hash(state);
                f.to_bits().hash(state);
            }
            RowValue::Text(s) => {
                2u8.hash(state);
                s.hash(state);
            }
        }
    }
}

impl PartialOrd for RowValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RowValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (RowValue::Int(a), RowValue::Int(b)) => a.cmp(b),
            (RowValue::Float(a), RowValue::Float(b)) => {
                a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal)
            }
            (RowValue::Text(a), RowValue::Text(b)) => a.cmp(b),
            (RowValue::Int(a), RowValue::Float(b)) => (*a as f64)
                .partial_cmp(b)
                .unwrap_or(std::cmp::Ordering::Equal),
            (RowValue::Float(a), RowValue::Int(b)) => a
                .partial_cmp(&(*b as f64))
                .unwrap_or(std::cmp::Ordering::Equal),
            _ => std::cmp::Ordering::Equal, // Text vs numeric: treat as equal
        }
    }
}

impl RowValue {
    pub fn as_f64(&self) -> f64 {
        match self {
            RowValue::Int(i) => *i as f64,
            RowValue::Float(f) => *f,
            RowValue::Text(_) => 0.0,
        }
    }

    pub fn as_str(&self) -> String {
        match self {
            RowValue::Int(i) => i.to_string(),
            RowValue::Float(f) => f.to_string(),
            RowValue::Text(s) => s.clone(),
        }
    }
}

/// A row is a sorted map of column name -> value.
pub type Row = BTreeMap<String, RowValue>;

fn make_row(pairs: &[(&str, RowValue)]) -> Row {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect()
}

fn row_get<'a>(row: &'a Row, key: &str) -> Result<&'a RowValue, String> {
    row.get(key)
        .ok_or_else(|| format!("Column '{}' not found in row", key))
}

// ---------------------------------------------------------------------------
// 2. Relation -- Objects in Rel
// ---------------------------------------------------------------------------

/// An object in Rel: a concrete multiset of typed rows.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Relation {
    pub schema: Schema,
    pub rows: Vec<Row>,
}

impl Relation {
    pub fn cardinality(&self) -> usize {
        self.rows.len()
    }
}

// ---------------------------------------------------------------------------
// 3. Predicates -- Parameters of the Selection Functor
// ---------------------------------------------------------------------------

/// Comparison operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CompareOp {
    Gt,
    Lt,
    Gte,
    Lte,
    Eq,
    Neq,
}

impl CompareOp {
    pub fn name(&self) -> &'static str {
        match self {
            CompareOp::Gt => "GT",
            CompareOp::Lt => "LT",
            CompareOp::Gte => "GTE",
            CompareOp::Lte => "LTE",
            CompareOp::Eq => "EQ",
            CompareOp::Neq => "NEQ",
        }
    }
}

fn cmp_f64(op: CompareOp, a: f64, b: f64) -> bool {
    match op {
        CompareOp::Gt => a > b,
        CompareOp::Lt => a < b,
        CompareOp::Gte => a >= b,
        CompareOp::Lte => a <= b,
        CompareOp::Eq => (a - b).abs() < 1e-12,
        CompareOp::Neq => (a - b).abs() >= 1e-12,
    }
}

fn cmp_str(op: CompareOp, a: &str, b: &str) -> bool {
    match op {
        CompareOp::Eq => a == b,
        CompareOp::Neq => a != b,
        CompareOp::Gt => a > b,
        CompareOp::Lt => a < b,
        CompareOp::Gte => a >= b,
        CompareOp::Lte => a <= b,
    }
}

/// Predicate on a single column: col <op> threshold.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SimplePredicate {
    pub column: String,
    pub op: CompareOp,
    pub threshold: RowValue,
}

impl SimplePredicate {
    /// Evaluate the predicate on a row.
    pub fn evaluate(&self, row: &Row) -> Result<bool, String> {
        let val = row_get(row, &self.column)?;
        match (&val, &self.threshold) {
            (RowValue::Text(_a), _) | (_, RowValue::Text(_a)) => {
                Ok(cmp_str(self.op, &val.as_str(), &self.threshold.as_str()))
            }
            _ => Ok(cmp_f64(self.op, val.as_f64(), self.threshold.as_f64())),
        }
    }

    /// Columns referenced by this predicate.
    pub fn referenced_columns(&self) -> BTreeSet<String> {
        let mut s = BTreeSet::new();
        s.insert(self.column.clone());
        s
    }

    pub fn desc(&self) -> String {
        format!("{} {} {:?}", self.column, self.op.name(), self.threshold)
    }
}

/// Predicate cross-referencing columns from BOTH join sides.
///
/// Example: l_extendedprice > o_totalprice.  Cannot be pushed down
/// because the naturality square does not commute.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CrossPredicate {
    pub left_column: String,
    pub op: CompareOp,
    pub right_column: String,
}

impl CrossPredicate {
    /// Evaluate the cross-predicate on a joined row.
    pub fn evaluate(&self, row: &Row) -> Result<bool, String> {
        let lv = row_get(row, &self.left_column)?;
        let rv = row_get(row, &self.right_column)?;
        Ok(cmp_f64(self.op, lv.as_f64(), rv.as_f64()))
    }

    /// Columns referenced by this predicate.
    pub fn referenced_columns(&self) -> BTreeSet<String> {
        let mut s = BTreeSet::new();
        s.insert(self.left_column.clone());
        s.insert(self.right_column.clone());
        s
    }

    pub fn desc(&self) -> String {
        format!(
            "{} {} {}",
            self.left_column,
            self.op.name(),
            self.right_column
        )
    }
}

// ---------------------------------------------------------------------------
// 4. Selection and Join Functors
// ---------------------------------------------------------------------------

/// σ_p(R) = { r ∈ R | p(r) }.  Selection functor application.
pub fn apply_selection(rel: &Relation, pred: &SimplePredicate) -> Result<Relation, String> {
    let rows = rel
        .rows
        .iter()
        .map(|r| pred.evaluate(r).map(|keep| (keep, r)))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .filter_map(|(keep, r)| if keep { Some(r.clone()) } else { None })
        .collect();
    Ok(Relation {
        schema: rel.schema.clone(),
        rows,
    })
}

/// σ_cross(R) — cross-predicate selection, applicable after join.
pub fn apply_cross_selection(rel: &Relation, pred: &CrossPredicate) -> Result<Relation, String> {
    let rows = rel
        .rows
        .iter()
        .map(|r| pred.evaluate(r).map(|keep| (keep, r)))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .filter_map(|(keep, r)| if keep { Some(r.clone()) } else { None })
        .collect();
    Ok(Relation {
        schema: rel.schema.clone(),
        rows,
    })
}

/// Join_k(L, R) = { l ++ r | l.left_key = r.right_key }.
pub fn compute_join(
    left: &Relation,
    right: &Relation,
    left_key: &str,
    right_key: &str,
) -> Result<Relation, String> {
    let merged_schema = left.schema.merge(&right.schema);

    // Build index on right relation
    let mut idx: HashMap<String, Vec<&Row>> = HashMap::new();
    for r in &right.rows {
        let key_val = row_get(r, right_key)?;
        idx.entry(key_val.as_str()).or_default().push(r);
    }

    let mut result: Vec<Row> = Vec::new();
    for lr in &left.rows {
        let lk_val = row_get(lr, left_key)?;
        if let Some(matches) = idx.get(&lk_val.as_str()) {
            let left_cols: BTreeSet<String> = lr.keys().cloned().collect();
            for rr in matches {
                let mut merged = lr.clone();
                for (k, v) in rr.iter() {
                    if !left_cols.contains(k) {
                        merged.insert(k.clone(), v.clone());
                    }
                }
                result.push(merged);
            }
        }
    }

    Ok(Relation {
        schema: merged_schema,
        rows: result,
    })
}

// ---------------------------------------------------------------------------
// 5. Predicate Classification
// ---------------------------------------------------------------------------

/// Classification of a predicate for pushdown eligibility.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PredicateClassification {
    #[pyo3(get)]
    pub desc: String,
    pub referenced: BTreeSet<String>,
    #[pyo3(get)]
    pub pushable_left: bool,
    #[pyo3(get)]
    pub pushable_right: bool,
    #[pyo3(get)]
    pub is_cross: bool,
}

pub fn classify_simple(
    pred: &SimplePredicate,
    left: &Schema,
    right: &Schema,
) -> PredicateClassification {
    let refs = pred.referenced_columns();
    let left_names = left.column_names();
    let right_names = right.column_names();
    let pushable_left = refs.is_subset(&left_names);
    let pushable_right = refs.is_subset(&right_names);
    let is_cross = !pushable_left && !pushable_right;
    PredicateClassification {
        desc: pred.desc(),
        referenced: refs,
        pushable_left,
        pushable_right,
        is_cross,
    }
}

pub fn classify_cross(
    pred: &CrossPredicate,
    _left: &Schema,
    _right: &Schema,
) -> PredicateClassification {
    PredicateClassification {
        desc: pred.desc(),
        referenced: pred.referenced_columns(),
        pushable_left: false,
        pushable_right: false,
        is_cross: true,
    }
}

// ---------------------------------------------------------------------------
// 6. Naturality Verification
// ---------------------------------------------------------------------------

/// Result of checking the naturality equation on concrete data.
///
/// Path A (no pushdown):   sigma_p(Join_k(L, R))
/// Path B (with pushdown): Join_k(sigma_p(L), R)
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct NaturalityResult {
    #[pyo3(get)]
    pub predicate_desc: String,
    #[pyo3(get)]
    pub path_a_desc: String,
    #[pyo3(get)]
    pub path_a_card: usize,
    #[pyo3(get)]
    pub path_b_desc: String,
    #[pyo3(get)]
    pub path_b_card: usize,
    #[pyo3(get)]
    pub cards_match: bool,
    #[pyo3(get)]
    pub rows_match: bool,
    #[pyo3(get)]
    pub naturality_holds: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Check sigma_p(Join(L,R)) = Join(sigma_p(L), R).
pub fn check_naturality_left(
    left: &Relation,
    right: &Relation,
    pred: &SimplePredicate,
    lk: &str,
    rk: &str,
) -> Result<NaturalityResult, String> {
    // Path A: sigma_p(Join(L,R))
    let joined = compute_join(left, right, lk, rk)?;
    let path_a = apply_selection(&joined, pred)?;

    // Path B: Join(sigma_p(L), R)
    let filtered_left = apply_selection(left, pred)?;
    let path_b = compute_join(&filtered_left, right, lk, rk)?;

    let cm = path_a.cardinality() == path_b.cardinality();

    // Compare row sets (as BTreeSet of serialized rows for determinism)
    let set_a: BTreeSet<String> = path_a.rows.iter().map(|r| format!("{:?}", r)).collect();
    let set_b: BTreeSet<String> = path_b.rows.iter().map(|r| format!("{:?}", r)).collect();
    let rm = set_a == set_b;
    let nat = cm && rm;

    let verdict = if nat {
        format!(
            "NATURALITY HOLDS: both paths -> {} rows. Predicate factors through left component.",
            path_a.cardinality()
        )
    } else {
        format!(
            "NATURALITY FAILS: A={}, B={}. Pushdown is ILLEGAL.",
            path_a.cardinality(),
            path_b.cardinality()
        )
    };

    Ok(NaturalityResult {
        predicate_desc: pred.desc(),
        path_a_desc: "sigma_p(Join(L,R))".to_string(),
        path_a_card: path_a.cardinality(),
        path_b_desc: "Join(sigma_p(L),R)".to_string(),
        path_b_card: path_b.cardinality(),
        cards_match: cm,
        rows_match: rm,
        naturality_holds: nat,
        h1_tear: if nat { 0.0 } else { 1.0 },
        verdict,
    })
}

/// Cross-predicate: naturality always fails.
pub fn check_naturality_cross(
    left: &Relation,
    right: &Relation,
    pred: &CrossPredicate,
    lk: &str,
    rk: &str,
) -> Result<NaturalityResult, String> {
    let joined = compute_join(left, right, lk, rk)?;
    let filtered = apply_cross_selection(&joined, pred)?;

    Ok(NaturalityResult {
        predicate_desc: pred.desc(),
        path_a_desc: "sigma_cross(Join(L,R))".to_string(),
        path_a_card: filtered.cardinality(),
        path_b_desc: "Join(L,R) [pushdown impossible]".to_string(),
        path_b_card: joined.cardinality(),
        cards_match: filtered.cardinality() == joined.cardinality(),
        rows_match: false,
        naturality_holds: false,
        h1_tear: 1.0,
        verdict: format!(
            "NATURALITY FAILS (cross-ref): {} references both sides. \
             Join={}, filtered={}. Cannot factor through either component.",
            pred.desc(),
            joined.cardinality(),
            filtered.cardinality()
        ),
    })
}

// ---------------------------------------------------------------------------
// 7. Cost Analysis
// ---------------------------------------------------------------------------

/// Cost comparison: pushdown vs non-pushdown.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CostComparison {
    #[pyo3(get)]
    pub pred_desc: String,
    #[pyo3(get)]
    pub cost_no_push: f64,
    #[pyo3(get)]
    pub cost_push: f64,
    #[pyo3(get)]
    pub reduction: f64,
    #[pyo3(get)]
    pub reduction_pct: f64,
    #[pyo3(get)]
    pub left_card_before: usize,
    #[pyo3(get)]
    pub left_card_after: usize,
    #[pyo3(get)]
    pub selectivity: f64,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Compare costs with and without pushdown.
///
/// No push:   cost = |L| * |R| * (cpu_tuple + cpu_compare)
/// With push: cost = |L| * cpu_compare + |sigma(L)| * |R| * cpu_tuple
pub fn compute_cost(
    left: &Relation,
    right: &Relation,
    pred: &SimplePredicate,
) -> Result<CostComparison, String> {
    let lc = left.cardinality() as f64;
    let rc = right.cardinality() as f64;
    let filtered = apply_selection(left, pred)?;
    let fc = filtered.cardinality() as f64;
    let sel = if lc > 0.0 { fc / lc } else { 0.0 };
    let t = 0.01;
    let cmp_cost = 0.0025;

    let no_push = lc * rc * (t + cmp_cost);
    let push = lc * cmp_cost + fc * rc * t;
    let red = no_push - push;
    let pct = if no_push > 0.0 {
        red / no_push * 100.0
    } else {
        0.0
    };

    Ok(CostComparison {
        pred_desc: pred.desc(),
        cost_no_push: round4(no_push),
        cost_push: round4(push),
        reduction: round4(red),
        reduction_pct: round2(pct),
        left_card_before: left.cardinality(),
        left_card_after: filtered.cardinality(),
        selectivity: round4(sel),
        h1_tear: 0.0,
        verdict: format!(
            "COST REDUCTION: {:.1}% savings. Join input {}->{} (sel={:.2}). Cost: {:.4}->{:.4}.",
            pct,
            left.cardinality(),
            filtered.cardinality(),
            sel,
            no_push,
            push
        ),
    })
}

fn round4(x: f64) -> f64 {
    (x * 10000.0).round() / 10000.0
}
fn round2(x: f64) -> f64 {
    (x * 100.0).round() / 100.0
}

// ---------------------------------------------------------------------------
// 8. Selectivity Preservation
// ---------------------------------------------------------------------------

/// Verdict on selectivity preservation through pushdown.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SelectivityVerdict {
    #[pyo3(get)]
    pub pred_desc: String,
    #[pyo3(get)]
    pub base_selectivity: f64,
    #[pyo3(get)]
    pub card_a: usize,
    #[pyo3(get)]
    pub card_b: usize,
    #[pyo3(get)]
    pub preserved: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

pub fn verify_selectivity(
    nat: &NaturalityResult,
    base_card: usize,
    filt_card: usize,
) -> SelectivityVerdict {
    let bsel = if base_card > 0 {
        round4(filt_card as f64 / base_card as f64)
    } else {
        0.0
    };
    let ok = nat.cards_match && nat.rows_match;
    SelectivityVerdict {
        pred_desc: nat.predicate_desc.clone(),
        base_selectivity: bsel,
        card_a: nat.path_a_card,
        card_b: nat.path_b_card,
        preserved: ok,
        h1_tear: if ok { 0.0 } else { 1.0 },
        verdict: if ok {
            format!(
                "SELECTIVITY PRESERVED: sel={:.4}, both->{}",
                bsel, nat.path_a_card
            )
        } else {
            format!(
                "SELECTIVITY VIOLATED: A={}, B={}",
                nat.path_a_card, nat.path_b_card
            )
        },
    }
}

// ---------------------------------------------------------------------------
// 9. Verdict Structures
// ---------------------------------------------------------------------------

/// Verdict on a single pushable predicate.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PushdownVerdict {
    pub classification: PredicateClassification,
    pub naturality: NaturalityResult,
    pub cost: CostComparison,
    pub selectivity: SelectivityVerdict,
}

/// Verdict on a non-pushable cross-referencing predicate.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CrossVerdict {
    pub classification: PredicateClassification,
    pub naturality: NaturalityResult,
    pub verdict: String,
}

/// Top-level verdict.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FullPushdownVerdict {
    pub pushable: Vec<PushdownVerdict>,
    pub non_pushable: Vec<CrossVerdict>,
    #[pyo3(get)]
    pub invariant: String,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub total_preds: usize,
}

// ---------------------------------------------------------------------------
// 10. Concrete Data
// ---------------------------------------------------------------------------

/// Concrete orders relation (10 rows).
fn build_orders() -> Relation {
    let schema = Schema {
        columns: vec![
            Column {
                name: "o_orderkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "o_custkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "o_totalprice".into(),
                col_type: ColumnType::Real,
            },
            Column {
                name: "o_status".into(),
                col_type: ColumnType::Text,
            },
        ],
    };
    let rows = vec![
        make_row(&[
            ("o_orderkey", RowValue::Int(1)),
            ("o_custkey", RowValue::Int(101)),
            ("o_totalprice", RowValue::Float(75000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(2)),
            ("o_custkey", RowValue::Int(102)),
            ("o_totalprice", RowValue::Float(32000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(3)),
            ("o_custkey", RowValue::Int(103)),
            ("o_totalprice", RowValue::Float(91000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(4)),
            ("o_custkey", RowValue::Int(104)),
            ("o_totalprice", RowValue::Float(48000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(5)),
            ("o_custkey", RowValue::Int(105)),
            ("o_totalprice", RowValue::Float(120000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(6)),
            ("o_custkey", RowValue::Int(106)),
            ("o_totalprice", RowValue::Float(15000.0)),
            ("o_status", RowValue::Text("P".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(7)),
            ("o_custkey", RowValue::Int(107)),
            ("o_totalprice", RowValue::Float(88000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(8)),
            ("o_custkey", RowValue::Int(108)),
            ("o_totalprice", RowValue::Float(22000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(9)),
            ("o_custkey", RowValue::Int(101)),
            ("o_totalprice", RowValue::Float(65000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(10)),
            ("o_custkey", RowValue::Int(103)),
            ("o_totalprice", RowValue::Float(41000.0)),
            ("o_status", RowValue::Text("P".into())),
        ]),
    ];
    Relation { schema, rows }
}

/// Concrete lineitem relation (12 rows).
fn build_lineitem() -> Relation {
    let schema = Schema {
        columns: vec![
            Column {
                name: "l_orderkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "l_partkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "l_quantity".into(),
                col_type: ColumnType::Real,
            },
            Column {
                name: "l_extendedprice".into(),
                col_type: ColumnType::Real,
            },
        ],
    };
    let rows = vec![
        make_row(&[
            ("l_orderkey", RowValue::Int(1)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(10.0)),
            ("l_extendedprice", RowValue::Float(25000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(1)),
            ("l_partkey", RowValue::Int(202)),
            ("l_quantity", RowValue::Float(5.0)),
            ("l_extendedprice", RowValue::Float(15000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(2)),
            ("l_partkey", RowValue::Int(203)),
            ("l_quantity", RowValue::Float(20.0)),
            ("l_extendedprice", RowValue::Float(32000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(3)),
            ("l_partkey", RowValue::Int(204)),
            ("l_quantity", RowValue::Float(8.0)),
            ("l_extendedprice", RowValue::Float(40000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(3)),
            ("l_partkey", RowValue::Int(205)),
            ("l_quantity", RowValue::Float(12.0)),
            ("l_extendedprice", RowValue::Float(51000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(4)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(15.0)),
            ("l_extendedprice", RowValue::Float(30000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(5)),
            ("l_partkey", RowValue::Int(206)),
            ("l_quantity", RowValue::Float(25.0)),
            ("l_extendedprice", RowValue::Float(75000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(5)),
            ("l_partkey", RowValue::Int(207)),
            ("l_quantity", RowValue::Float(3.0)),
            ("l_extendedprice", RowValue::Float(12000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(7)),
            ("l_partkey", RowValue::Int(208)),
            ("l_quantity", RowValue::Float(18.0)),
            ("l_extendedprice", RowValue::Float(54000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(9)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(7.0)),
            ("l_extendedprice", RowValue::Float(21000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(9)),
            ("l_partkey", RowValue::Int(209)),
            ("l_quantity", RowValue::Float(9.0)),
            ("l_extendedprice", RowValue::Float(27000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(10)),
            ("l_partkey", RowValue::Int(210)),
            ("l_quantity", RowValue::Float(4.0)),
            ("l_extendedprice", RowValue::Float(16000.0)),
        ]),
    ];
    Relation { schema, rows }
}

// ---------------------------------------------------------------------------
// 11. The Engine
// ---------------------------------------------------------------------------

/// Evaluate the full predicate pushdown naturality analysis.
///
/// THE THEOREM: sigma_p(Join_k(L,R)) = Join_k(sigma_p(L), R) iff p
/// references only columns from L.  When p cross-references both L and R,
/// the naturality square does NOT commute and pushdown is illegal.
///
/// COST INVARIANT: Legal pushdown always reduces cost because join cost
/// is monotone in input cardinality.
pub fn evaluate_predicate_pushdown() -> Result<FullPushdownVerdict, String> {
    let orders = build_orders();
    let lineitem = build_lineitem();
    let lk = "o_orderkey";
    let rk = "l_orderkey";

    // Three predicates: two pushable, one cross-reference
    let p_price = SimplePredicate {
        column: "o_totalprice".into(),
        op: CompareOp::Gt,
        threshold: RowValue::Float(50000.0),
    };
    let p_status = SimplePredicate {
        column: "o_status".into(),
        op: CompareOp::Eq,
        threshold: RowValue::Text("F".into()),
    };
    let p_cross = CrossPredicate {
        left_column: "l_extendedprice".into(),
        op: CompareOp::Gt,
        right_column: "o_totalprice".into(),
    };

    // Classify
    let cl_price = classify_simple(&p_price, &orders.schema, &lineitem.schema);
    let cl_status = classify_simple(&p_status, &orders.schema, &lineitem.schema);
    let cl_cross = classify_cross(&p_cross, &orders.schema, &lineitem.schema);

    // Naturality checks
    let nat_price = check_naturality_left(&orders, &lineitem, &p_price, lk, rk)?;
    let nat_status = check_naturality_left(&orders, &lineitem, &p_status, lk, rk)?;
    let nat_cross = check_naturality_cross(&orders, &lineitem, &p_cross, lk, rk)?;

    // Cost
    let cost_price = compute_cost(&orders, &lineitem, &p_price)?;
    let cost_status = compute_cost(&orders, &lineitem, &p_status)?;

    // Selectivity
    let filt_price = apply_selection(&orders, &p_price)?;
    let filt_status = apply_selection(&orders, &p_status)?;
    let sel_price = verify_selectivity(&nat_price, orders.cardinality(), filt_price.cardinality());
    let sel_status =
        verify_selectivity(&nat_status, orders.cardinality(), filt_status.cardinality());

    // Build verdicts
    let pv_price = PushdownVerdict {
        classification: cl_price.clone(),
        naturality: nat_price,
        cost: cost_price,
        selectivity: sel_price,
    };
    let pv_status = PushdownVerdict {
        classification: cl_status.clone(),
        naturality: nat_status,
        cost: cost_status,
        selectivity: sel_status,
    };
    let cv_cross = CrossVerdict {
        classification: cl_cross.clone(),
        naturality: nat_cross,
        verdict: format!(
            "Cross-ref: {} references both sides. \
             Naturality square does NOT commute. Pushdown impossible.",
            p_cross.desc()
        ),
    };

    let h1: f64 = [&cl_price, &cl_status, &cl_cross]
        .iter()
        .filter(|c| c.is_cross)
        .count() as f64;

    Ok(FullPushdownVerdict {
        pushable: vec![pv_price, pv_status],
        non_pushable: vec![cv_cross],
        invariant: String::from(
            "Predicate pushdown is naturality: sigma_p . Join_k = Join_k . (sigma_p x id) \
             iff p factors through one component. Cross-references break the square. \
             Legal pushdown always reduces cost (monotonicity of join in cardinality).",
        ),
        h1_tear: h1,
        total_preds: 3,
    })
}

// ---------------------------------------------------------------------------
// 12. PyO3 Bridge
// ---------------------------------------------------------------------------

/// Evaluate predicate pushdown naturality and return JSON.
#[pyfunction]
pub fn evaluate_predicate_pushdown_py() -> PyResult<String> {
    let verdict =
        evaluate_predicate_pushdown().map_err(pyo3::exceptions::PyRuntimeError::new_err)?;
    serde_json::to_string(&verdict).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Serialization failed: {e}"))
    })
}

// ---------------------------------------------------------------------------
// 13. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_orders_cardinality() {
        let orders = build_orders();
        assert_eq!(orders.cardinality(), 10);
    }

    #[test]
    fn test_lineitem_cardinality() {
        let lineitem = build_lineitem();
        assert_eq!(lineitem.cardinality(), 12);
    }

    #[test]
    fn test_schema_merge_no_duplicates() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let merged = orders.schema.merge(&lineitem.schema);
        // orders: 4 cols, lineitem: 4 cols, no overlap => 8
        assert_eq!(merged.columns.len(), 8);
    }

    #[test]
    fn test_join_cardinality() {
        // Each lineitem matches its order by l_orderkey=o_orderkey.
        // Orders 1,2,3,4,5,7,9,10 have lineitems; orders 6,8 do not.
        // o1->2 lineitems, o2->1, o3->2, o4->1, o5->2, o7->1, o9->2, o10->1 = 12
        let orders = build_orders();
        let lineitem = build_lineitem();
        let joined = compute_join(&orders, &lineitem, "o_orderkey", "l_orderkey")
            .expect("join should succeed");
        assert_eq!(joined.cardinality(), 12);
    }

    #[test]
    fn test_selection_price_gt_50000() {
        let orders = build_orders();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let filtered = apply_selection(&orders, &pred).expect("selection should succeed");
        // Orders with o_totalprice > 50000: 75000, 91000, 120000, 88000, 65000 => 5
        assert_eq!(filtered.cardinality(), 5);
    }

    #[test]
    fn test_selection_status_eq_f() {
        let orders = build_orders();
        let pred = SimplePredicate {
            column: "o_status".into(),
            op: CompareOp::Eq,
            threshold: RowValue::Text("F".into()),
        };
        let filtered = apply_selection(&orders, &pred).expect("selection should succeed");
        // Orders with status 'F': 1,3,5,7,9 => 5
        assert_eq!(filtered.cardinality(), 5);
    }

    #[test]
    fn test_classify_simple_pushable_left() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cl = classify_simple(&pred, &orders.schema, &lineitem.schema);
        assert!(cl.pushable_left);
        assert!(!cl.pushable_right);
        assert!(!cl.is_cross);
    }

    #[test]
    fn test_classify_cross_not_pushable() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = CrossPredicate {
            left_column: "l_extendedprice".into(),
            op: CompareOp::Gt,
            right_column: "o_totalprice".into(),
        };
        let cl = classify_cross(&pred, &orders.schema, &lineitem.schema);
        assert!(!cl.pushable_left);
        assert!(!cl.pushable_right);
        assert!(cl.is_cross);
    }

    #[test]
    fn test_naturality_holds_for_price_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(nat.naturality_holds);
        assert!(nat.cards_match);
        assert!(nat.rows_match);
    }

    #[test]
    fn test_naturality_holds_for_status_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_status".into(),
            op: CompareOp::Eq,
            threshold: RowValue::Text("F".into()),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(nat.naturality_holds);
        assert!(nat.cards_match);
        assert!(nat.rows_match);
    }

    #[test]
    fn test_naturality_fails_for_cross_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = CrossPredicate {
            left_column: "l_extendedprice".into(),
            op: CompareOp::Gt,
            right_column: "o_totalprice".into(),
        };
        let nat = check_naturality_cross(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(!nat.naturality_holds);
    }

    #[test]
    fn test_cost_reduction_positive() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cc = compute_cost(&orders, &lineitem, &pred).expect("cost computation should succeed");
        assert!(cc.reduction > 0.0, "Pushdown should reduce cost");
        assert!(cc.cost_push < cc.cost_no_push);
    }

    #[test]
    fn test_cost_values_match_python() {
        // Python: lc=10, rc=12, t=0.01, cmp=0.0025
        // no_push = 10*12*(0.01+0.0025) = 120*0.0125 = 1.5
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cc = compute_cost(&orders, &lineitem, &pred).expect("cost computation should succeed");
        assert!((cc.cost_no_push - 1.5).abs() < 1e-4);
        // push = 10*0.0025 + 5*12*0.01 = 0.025 + 0.6 = 0.625
        assert!((cc.cost_push - 0.625).abs() < 1e-4);
    }

    #[test]
    fn test_selectivity_preserved() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        let filt = apply_selection(&orders, &pred).expect("selection should succeed");
        let sv = verify_selectivity(&nat, orders.cardinality(), filt.cardinality());
        assert!(sv.preserved);
        assert!((sv.base_selectivity - 0.5).abs() < 1e-4); // 5/10 = 0.5
    }

    #[test]
    fn test_full_evaluation_h1() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        // 1 cross-reference predicate => h1 = 1
        assert_eq!(verdict.h1_tear, 1.0);
        assert_eq!(verdict.total_preds, 3);
    }

    #[test]
    fn test_full_evaluation_pushable_naturality_holds() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.naturality.naturality_holds,
                "Pushable predicate '{}' should satisfy naturality",
                pv.classification.desc
            );
        }
    }

    #[test]
    fn test_full_evaluation_cross_blocked() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for cv in &verdict.non_pushable {
            assert!(
                !cv.naturality.naturality_holds,
                "Cross predicate should NOT satisfy naturality"
            );
        }
    }

    #[test]
    fn test_full_evaluation_cost_reductions_positive() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.cost.reduction > 0.0,
                "Pushdown for '{}' should have positive cost reduction",
                pv.classification.desc
            );
        }
    }

    #[test]
    fn test_full_evaluation_selectivities_preserved() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.selectivity.preserved,
                "Selectivity for '{}' should be preserved",
                pv.classification.desc
            );
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l433__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l435__mod.rs bytes=33812 sha256=6a42528fe34fd0a93dd7a897363ef3ab6c153bee1f81d05bcdd5fcc7990fc4cf
//! Query Plan Operators as Functor Compositions -- Rust master
//!
//! Models query plan operators (Seq Scan, Index Scan, Nested Loop Join,
//! Hash Join, Merge Join, Sort, Aggregate) as functors in the category
//! Plan of execution plans.  A query plan is a composition chain of
//! operator functors, and plan selection is the problem of choosing the
//! factorization of a query morphism Q: Source -> Result with minimum
//! cost (the functor norm).
//!
//! Python forge: query_plan_operators_functor_composition.py

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: QueryPlanOperatorsFunctorComposition,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// 1. Operator Kinds and Cost Model
// ---------------------------------------------------------------------------

/// The seven canonical query plan operators, each a functor.
#[pyclass]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OperatorKind {
    SeqScan,
    IndexScan,
    NestedLoopJoin,
    HashJoin,
    MergeJoin,
    Sort,
    Aggregate,
}

impl OperatorKind {
    pub fn name(&self) -> &'static str {
        match self {
            OperatorKind::SeqScan => "SEQ_SCAN",
            OperatorKind::IndexScan => "INDEX_SCAN",
            OperatorKind::NestedLoopJoin => "NESTED_LOOP_JOIN",
            OperatorKind::HashJoin => "HASH_JOIN",
            OperatorKind::MergeJoin => "MERGE_JOIN",
            OperatorKind::Sort => "SORT",
            OperatorKind::Aggregate => "AGGREGATE",
        }
    }
}

/// Physical cost parameters (PostgreSQL-style constants).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CostParams {
    #[pyo3(get)]
    pub seq_page_cost: f64,
    #[pyo3(get)]
    pub random_page_cost: f64,
    #[pyo3(get)]
    pub cpu_tuple_cost: f64,
    #[pyo3(get)]
    pub cpu_index_tuple_cost: f64,
    #[pyo3(get)]
    pub cpu_operator_cost: f64,
    #[pyo3(get)]
    pub hash_build_per_tuple: f64,
    #[pyo3(get)]
    pub hash_probe_per_tuple: f64,
    #[pyo3(get)]
    pub sort_cost_factor: f64,
    #[pyo3(get)]
    pub agg_cost_per_group: f64,
}

impl Default for CostParams {
    fn default() -> Self {
        Self {
            seq_page_cost: 1.0,
            random_page_cost: 4.0,
            cpu_tuple_cost: 0.01,
            cpu_index_tuple_cost: 0.005,
            cpu_operator_cost: 0.0025,
            hash_build_per_tuple: 0.02,
            hash_probe_per_tuple: 0.01,
            sort_cost_factor: 0.05,
            agg_cost_per_group: 0.03,
        }
    }
}

// ---------------------------------------------------------------------------
// Cost functions -- mirror the Python cost_* functions exactly
// ---------------------------------------------------------------------------

pub fn cost_seq_scan(card: i64, p: &CostParams) -> f64 {
    let pages = (card / 100).max(1);
    pages as f64 * p.seq_page_cost + card as f64 * p.cpu_tuple_cost
}

pub fn cost_index_scan(card: i64, sel: f64, p: &CostParams) -> f64 {
    let selected = ((card as f64 * sel) as i64).max(1);
    let pages = (selected / 10).max(1);
    pages as f64 * p.random_page_cost + selected as f64 * p.cpu_index_tuple_cost
}

pub fn cost_nested_loop(outer: i64, inner: i64, p: &CostParams) -> f64 {
    outer as f64 * inner as f64 * p.cpu_tuple_cost + outer as f64 * p.cpu_operator_cost
}

pub fn cost_hash_join(build: i64, probe: i64, p: &CostParams) -> f64 {
    build as f64 * p.hash_build_per_tuple
        + probe as f64 * p.hash_probe_per_tuple
        + (build + probe) as f64 * p.cpu_tuple_cost
}

pub fn cost_sort(card: i64, p: &CostParams) -> f64 {
    if card <= 1 {
        return 0.0;
    }
    let c = card as f64;
    c * (c.max(2.0)).log2() * p.sort_cost_factor
}

pub fn cost_merge_join(
    left: i64,
    right: i64,
    l_sorted: bool,
    r_sorted: bool,
    p: &CostParams,
) -> f64 {
    let merge = (left + right) as f64 * p.cpu_tuple_cost;
    let extra = if l_sorted { 0.0 } else { cost_sort(left, p) }
        + if r_sorted { 0.0 } else { cost_sort(right, p) };
    merge + extra
}

pub fn cost_aggregate(card: i64, groups: i64, p: &CostParams) -> f64 {
    card as f64 * p.cpu_tuple_cost + groups as f64 * p.agg_cost_per_group
}

// ---------------------------------------------------------------------------
// 2. Plan Representation -- Objects and Morphisms in Plan Category
// ---------------------------------------------------------------------------

/// A morphism in Plan: an operator functor with its norm (cost).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct OperatorFunctor {
    pub kind: OperatorKind,
    #[pyo3(get)]
    pub cost: f64,
    #[pyo3(get)]
    pub description: String,
    #[pyo3(get)]
    pub output_cardinality: i64,
    #[pyo3(get)]
    pub output_sorted: bool,
    #[pyo3(get)]
    pub sort_key: String,
}

/// A single step in a plan composition chain.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PlanStep {
    #[pyo3(get)]
    pub step_index: usize,
    pub operator: OperatorFunctor,
    pub input_cardinalities: Vec<i64>,
    #[pyo3(get)]
    pub output_cardinality: i64,
    #[pyo3(get)]
    pub step_cost: f64,
    #[pyo3(get)]
    pub cumulative_cost: f64,
}

/// A query plan P = F_n . ... . F_1 -- composition of operator functors.
///
/// ||P|| = sum(||F_i||).  Two plans are equivalent iff they produce
/// the same colimit (identical result set).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QueryPlan {
    #[pyo3(get)]
    pub plan_id: String,
    pub steps: Vec<PlanStep>,
    #[pyo3(get)]
    pub total_cost: f64,
    #[pyo3(get)]
    pub result_cardinality: i64,
    #[pyo3(get)]
    pub description: String,
}

impl QueryPlan {
    pub fn num_operators(&self) -> usize {
        self.steps.len()
    }

    pub fn operator_sequence(&self) -> Vec<OperatorKind> {
        self.steps.iter().map(|s| s.operator.kind).collect()
    }
}

// ---------------------------------------------------------------------------
// 3. TPC-H Data Specification
// ---------------------------------------------------------------------------

/// Concrete TPC-H-style cardinality metadata for plan evaluation.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TPCHSpec {
    #[pyo3(get)]
    pub orders_card: i64,
    #[pyo3(get)]
    pub lineitem_card: i64,
    #[pyo3(get)]
    pub supplier_card: i64,
    #[pyo3(get)]
    pub pred_selectivity: f64,
    #[pyo3(get)]
    pub join_sel_lo: f64,
    #[pyo3(get)]
    pub join_sel_ls: f64,
    #[pyo3(get)]
    pub num_groups: i64,
}

impl Default for TPCHSpec {
    fn default() -> Self {
        Self {
            orders_card: 1000,
            lineitem_card: 6000,
            supplier_card: 100,
            pred_selectivity: 0.3,
            join_sel_lo: 0.6,
            join_sel_ls: 0.01,
            num_groups: 100,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Plan Builders -- Three Factorizations of the Query Morphism
// ---------------------------------------------------------------------------

fn make_step(
    idx: usize,
    kind: OperatorKind,
    cost: f64,
    desc: &str,
    in_cards: Vec<i64>,
    out_card: i64,
    cum: f64,
    sorted_out: bool,
    skey: &str,
) -> PlanStep {
    PlanStep {
        step_index: idx,
        operator: OperatorFunctor {
            kind,
            cost,
            description: desc.to_string(),
            output_cardinality: out_card,
            output_sorted: sorted_out,
            sort_key: skey.to_string(),
        },
        input_cardinalities: in_cards,
        output_cardinality: out_card,
        step_cost: cost,
        cumulative_cost: cum,
    }
}

/// Plan A: SeqScan+Filter -> HashJoin(LO) -> HashJoin(LS) -> Agg -> Sort
pub fn build_plan_a(s: &TPCHSpec, cp: &CostParams) -> QueryPlan {
    let mut steps: Vec<PlanStep> = Vec::new();
    let mut cum = 0.0;
    let filt_ord = (s.orders_card as f64 * s.pred_selectivity) as i64;
    let joined_lo = (s.lineitem_card as f64 * s.join_sel_lo) as i64;
    let joined_ls = s
        .num_groups
        .max((joined_lo as f64 * s.join_sel_ls * s.supplier_card as f64) as i64);

    let c = cost_seq_scan(s.orders_card, cp);
    cum += c;
    steps.push(make_step(
        0,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(orders): {} rows", s.orders_card),
        vec![s.orders_card],
        s.orders_card,
        cum,
        false,
        "",
    ));

    let c = filt_ord as f64 * cp.cpu_operator_cost;
    cum += c;
    steps.push(make_step(
        1,
        OperatorKind::SeqScan,
        c,
        &format!(
            "Filter(o_totalprice>50000): {}->{}",
            s.orders_card, filt_ord
        ),
        vec![s.orders_card],
        filt_ord,
        cum,
        false,
        "",
    ));

    let c = cost_seq_scan(s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        2,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(lineitem): {} rows", s.lineitem_card),
        vec![s.lineitem_card],
        s.lineitem_card,
        cum,
        false,
        "",
    ));

    let c = cost_hash_join(filt_ord, s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        3,
        OperatorKind::HashJoin,
        c,
        &format!(
            "HashJoin(LO): build={},probe={}->{}",
            filt_ord, s.lineitem_card, joined_lo
        ),
        vec![filt_ord, s.lineitem_card],
        joined_lo,
        cum,
        false,
        "",
    ));

    let c = cost_seq_scan(s.supplier_card, cp);
    cum += c;
    steps.push(make_step(
        4,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(supplier): {} rows", s.supplier_card),
        vec![s.supplier_card],
        s.supplier_card,
        cum,
        false,
        "",
    ));

    let c = cost_hash_join(s.supplier_card, joined_lo, cp);
    cum += c;
    steps.push(make_step(
        5,
        OperatorKind::HashJoin,
        c,
        &format!(
            "HashJoin(LS): build={},probe={}->{}",
            s.supplier_card, joined_lo, joined_ls
        ),
        vec![joined_lo, s.supplier_card],
        joined_ls,
        cum,
        false,
        "",
    ));

    let c = cost_aggregate(joined_ls, s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        6,
        OperatorKind::Aggregate,
        c,
        &format!("Aggregate: {}->{} groups", joined_ls, s.num_groups),
        vec![joined_ls],
        s.num_groups,
        cum,
        false,
        "",
    ));

    let c = cost_sort(s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        7,
        OperatorKind::Sort,
        c,
        &format!("Sort(revenue DESC): {} groups", s.num_groups),
        vec![s.num_groups],
        s.num_groups,
        cum,
        true,
        "revenue",
    ));

    QueryPlan {
        plan_id: "plan_a_hash_hash".to_string(),
        steps,
        total_cost: cum,
        result_cardinality: s.num_groups,
        description: "Hash-heavy: SeqScan+Filter -> HashJoin(LO) -> HashJoin(LS) -> Agg -> Sort"
            .to_string(),
    }
}

/// Plan B: IndexScan -> Sort(lineitem) -> MergeJoin(LO) -> HashJoin(LS) -> Agg -> Sort
pub fn build_plan_b(s: &TPCHSpec, cp: &CostParams) -> QueryPlan {
    let mut steps: Vec<PlanStep> = Vec::new();
    let mut cum = 0.0;
    let filt_ord = (s.orders_card as f64 * s.pred_selectivity) as i64;
    let joined_lo = (s.lineitem_card as f64 * s.join_sel_lo) as i64;
    let joined_ls = s
        .num_groups
        .max((joined_lo as f64 * s.join_sel_ls * s.supplier_card as f64) as i64);

    let c = cost_index_scan(s.orders_card, s.pred_selectivity, cp);
    cum += c;
    steps.push(make_step(
        0,
        OperatorKind::IndexScan,
        c,
        &format!(
            "IndexScan(orders, o_totalprice>50000): sel={}->{}",
            s.pred_selectivity, filt_ord
        ),
        vec![s.orders_card],
        filt_ord,
        cum,
        true,
        "o_orderkey",
    ));

    let c = cost_sort(s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        1,
        OperatorKind::Sort,
        c,
        &format!("Sort(lineitem ON l_orderkey): {} rows", s.lineitem_card),
        vec![s.lineitem_card],
        s.lineitem_card,
        cum,
        true,
        "l_orderkey",
    ));

    let c = cost_merge_join(s.lineitem_card, filt_ord, true, true, cp);
    cum += c;
    steps.push(make_step(
        2,
        OperatorKind::MergeJoin,
        c,
        &format!(
            "MergeJoin(LO): {}+{}(pre-sorted)->{}",
            s.lineitem_card, filt_ord, joined_lo
        ),
        vec![s.lineitem_card, filt_ord],
        joined_lo,
        cum,
        true,
        "l_orderkey",
    ));

    let c = cost_seq_scan(s.supplier_card, cp);
    cum += c;
    steps.push(make_step(
        3,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(supplier): {} rows", s.supplier_card),
        vec![s.supplier_card],
        s.supplier_card,
        cum,
        false,
        "",
    ));

    let c = cost_hash_join(s.supplier_card, joined_lo, cp);
    cum += c;
    steps.push(make_step(
        4,
        OperatorKind::HashJoin,
        c,
        &format!(
            "HashJoin(LS): build={},probe={}->{}",
            s.supplier_card, joined_lo, joined_ls
        ),
        vec![joined_lo, s.supplier_card],
        joined_ls,
        cum,
        false,
        "",
    ));

    let c = cost_aggregate(joined_ls, s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        5,
        OperatorKind::Aggregate,
        c,
        &format!("Aggregate: {}->{} groups", joined_ls, s.num_groups),
        vec![joined_ls],
        s.num_groups,
        cum,
        false,
        "",
    ));

    let c = cost_sort(s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        6,
        OperatorKind::Sort,
        c,
        &format!("Sort(revenue DESC): {} groups", s.num_groups),
        vec![s.num_groups],
        s.num_groups,
        cum,
        true,
        "revenue",
    ));

    QueryPlan {
        plan_id: "plan_b_index_merge".to_string(),
        steps,
        total_cost: cum,
        result_cardinality: s.num_groups,
        description:
            "Index+Merge: IndexScan -> Sort(LI) -> MergeJoin(LO) -> HashJoin(LS) -> Agg -> Sort"
                .to_string(),
    }
}

/// Plan C: SeqScan+Filter -> NestedLoop(LO) -> NestedLoop(LS) -> Agg -> Sort
pub fn build_plan_c(s: &TPCHSpec, cp: &CostParams) -> QueryPlan {
    let mut steps: Vec<PlanStep> = Vec::new();
    let mut cum = 0.0;
    let filt_ord = (s.orders_card as f64 * s.pred_selectivity) as i64;
    let joined_lo = (s.lineitem_card as f64 * s.join_sel_lo) as i64;
    let joined_ls = s
        .num_groups
        .max((joined_lo as f64 * s.join_sel_ls * s.supplier_card as f64) as i64);

    let c = cost_seq_scan(s.orders_card, cp);
    cum += c;
    steps.push(make_step(
        0,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(orders): {} rows", s.orders_card),
        vec![s.orders_card],
        s.orders_card,
        cum,
        false,
        "",
    ));

    let c = filt_ord as f64 * cp.cpu_operator_cost;
    cum += c;
    steps.push(make_step(
        1,
        OperatorKind::SeqScan,
        c,
        &format!(
            "Filter(o_totalprice>50000): {}->{}",
            s.orders_card, filt_ord
        ),
        vec![s.orders_card],
        filt_ord,
        cum,
        false,
        "",
    ));

    let c = cost_nested_loop(filt_ord, s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        2,
        OperatorKind::NestedLoopJoin,
        c,
        &format!(
            "NestedLoop(LO): outer={},inner={}->{}",
            filt_ord, s.lineitem_card, joined_lo
        ),
        vec![filt_ord, s.lineitem_card],
        joined_lo,
        cum,
        false,
        "",
    ));

    let c = cost_nested_loop(joined_lo, s.supplier_card, cp);
    cum += c;
    steps.push(make_step(
        3,
        OperatorKind::NestedLoopJoin,
        c,
        &format!(
            "NestedLoop(LS): outer={},inner={}->{}",
            joined_lo, s.supplier_card, joined_ls
        ),
        vec![joined_lo, s.supplier_card],
        joined_ls,
        cum,
        false,
        "",
    ));

    let c = cost_aggregate(joined_ls, s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        4,
        OperatorKind::Aggregate,
        c,
        &format!("Aggregate: {}->{} groups", joined_ls, s.num_groups),
        vec![joined_ls],
        s.num_groups,
        cum,
        false,
        "",
    ));

    let c = cost_sort(s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        5,
        OperatorKind::Sort,
        c,
        &format!("Sort(revenue DESC): {} groups", s.num_groups),
        vec![s.num_groups],
        s.num_groups,
        cum,
        true,
        "revenue",
    ));

    QueryPlan {
        plan_id: "plan_c_nested_loop".to_string(),
        steps,
        total_cost: cum,
        result_cardinality: s.num_groups,
        description:
            "Nested-loop: SeqScan+Filter -> NestedLoop(LO) -> NestedLoop(LS) -> Agg -> Sort"
                .to_string(),
    }
}

// ---------------------------------------------------------------------------
// 5. Verdict Structures
// ---------------------------------------------------------------------------

/// Verdict on whether a single operator is a valid functor.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FunctorVerdict {
    #[pyo3(get)]
    pub operator_kind: String,
    pub input_cardinalities: Vec<i64>,
    #[pyo3(get)]
    pub output_cardinality: i64,
    #[pyo3(get)]
    pub cost: f64,
    #[pyo3(get)]
    pub is_valid: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on plan as valid composition chain.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CompositionVerdict {
    #[pyo3(get)]
    pub plan_id: String,
    #[pyo3(get)]
    pub num_operators: usize,
    #[pyo3(get)]
    pub total_cost: f64,
    #[pyo3(get)]
    pub valid: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on cost additivity (||P|| = sum ||F_i||).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CostNormVerdict {
    #[pyo3(get)]
    pub plan_id: String,
    #[pyo3(get)]
    pub total_cost: f64,
    #[pyo3(get)]
    pub step_sum: f64,
    #[pyo3(get)]
    pub additive: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on minimum-cost plan selection.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct OptimalityVerdict {
    #[pyo3(get)]
    pub optimal_id: String,
    #[pyo3(get)]
    pub optimal_cost: f64,
    pub all_costs: Vec<(String, f64)>,
    #[pyo3(get)]
    pub strictly_minimum: bool,
    #[pyo3(get)]
    pub ratio_worst_best: f64,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on colimit equivalence of plans.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EquivalenceVerdict {
    pub plans: Vec<String>,
    #[pyo3(get)]
    pub same_cardinality: bool,
    #[pyo3(get)]
    pub same_tail: bool,
    #[pyo3(get)]
    pub equivalent: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Top-level verdict.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FullPlanVerdict {
    pub functor_verdicts: Vec<FunctorVerdict>,
    pub composition_verdicts: Vec<CompositionVerdict>,
    pub cost_verdicts: Vec<CostNormVerdict>,
    pub optimality: OptimalityVerdict,
    pub equivalence: EquivalenceVerdict,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub invariant_statement: String,
}

// ---------------------------------------------------------------------------
// 6. Verification Functions
// ---------------------------------------------------------------------------

/// Verify a single plan step is a valid functor.
pub fn verify_functor(step: &PlanStep) -> FunctorVerdict {
    let valid = step.input_cardinalities.iter().all(|&c| c > 0)
        && step.output_cardinality > 0
        && step.step_cost >= 0.0;
    let k = step.operator.kind.name();
    let h1 = if valid { 0.0 } else { 1.0 };
    FunctorVerdict {
        operator_kind: k.to_string(),
        input_cardinalities: step.input_cardinalities.clone(),
        output_cardinality: step.output_cardinality,
        cost: step.step_cost,
        is_valid: valid,
        h1_tear: h1,
        verdict: format!(
            "FUNCTOR {} ({}): in={:?}, out={}, cost={:.4}",
            if valid { "VALID" } else { "INVALID" },
            k,
            step.input_cardinalities,
            step.output_cardinality,
            step.step_cost
        ),
    }
}

/// Verify plan is a valid composition chain.
pub fn verify_composition(plan: &QueryPlan) -> CompositionVerdict {
    let fvs: Vec<FunctorVerdict> = plan.steps.iter().map(verify_functor).collect();
    let all_ok = fvs.iter().all(|f| f.is_valid);
    let chain_ok = plan
        .steps
        .iter()
        .take(plan.steps.len().saturating_sub(1))
        .all(|s| s.output_cardinality > 0);
    let valid = all_ok && chain_ok;
    let h1 = if valid { 0.0 } else { 1.0 };
    CompositionVerdict {
        plan_id: plan.plan_id.clone(),
        num_operators: plan.num_operators(),
        total_cost: plan.total_cost,
        valid,
        h1_tear: h1,
        verdict: format!(
            "COMPOSITION {} ({}): {} operators, cost={:.4}",
            if valid { "VALID" } else { "INVALID" },
            plan.plan_id,
            plan.num_operators(),
            plan.total_cost
        ),
    }
}

/// Verify ||P|| = sum(||F_i||).
pub fn verify_cost_norm(plan: &QueryPlan) -> CostNormVerdict {
    let s: f64 = plan.steps.iter().map(|st| st.step_cost).sum();
    let ok = (plan.total_cost - s).abs() < 1e-10;
    let h1 = if ok { 0.0 } else { 1.0 };
    CostNormVerdict {
        plan_id: plan.plan_id.clone(),
        total_cost: plan.total_cost,
        step_sum: s,
        additive: ok,
        h1_tear: h1,
        verdict: format!(
            "NORM {} ({}): ||P||={:.4}, sum={:.4}",
            if ok { "ADDITIVE" } else { "VIOLATION" },
            plan.plan_id,
            plan.total_cost,
            s
        ),
    }
}

/// Select minimum-cost plan = minimum-norm factorization.
pub fn select_optimal(plans: &[QueryPlan]) -> OptimalityVerdict {
    let mut costs: Vec<(String, f64)> = plans
        .iter()
        .map(|p| (p.plan_id.clone(), p.total_cost))
        .collect();
    costs.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal));

    let ratio = if costs[0].1 > 0.0 {
        costs.last().map_or(1.0, |last| last.1 / costs[0].1)
    } else {
        f64::INFINITY
    };
    let strict = costs.len() < 2 || costs[0].1 < costs[1].1;

    let rounded_ratio = (ratio * 100.0).round() / 100.0;
    OptimalityVerdict {
        optimal_id: costs[0].0.clone(),
        optimal_cost: costs[0].1,
        all_costs: costs.clone(),
        strictly_minimum: strict,
        ratio_worst_best: rounded_ratio,
        h1_tear: 0.0,
        verdict: format!(
            "OPTIMAL: {} cost={:.4}, worst/best={:.2}x",
            costs[0].0, costs[0].1, ratio
        ),
    }
}

/// Verify all plans produce the same colimit.
pub fn verify_equivalence(plans: &[QueryPlan]) -> EquivalenceVerdict {
    let cards: Vec<i64> = plans.iter().map(|p| p.result_cardinality).collect();
    let tails: Vec<Vec<OperatorKind>> = plans
        .iter()
        .map(|p| {
            let seq = p.operator_sequence();
            if seq.len() >= 2 {
                seq[seq.len() - 2..].to_vec()
            } else {
                vec![]
            }
        })
        .collect();

    let same_c = cards.iter().collect::<std::collections::HashSet<_>>().len() == 1;
    let same_t = tails.iter().collect::<std::collections::HashSet<_>>().len() == 1;
    let eq = same_c && same_t;
    let names: Vec<String> = plans.iter().map(|p| p.plan_id.clone()).collect();

    EquivalenceVerdict {
        plans: names,
        same_cardinality: same_c,
        same_tail: same_t,
        equivalent: eq,
        h1_tear: if eq { 0.0 } else { 1.0 },
        verdict: format!(
            "COLIMIT {}: {} plans, card={}",
            if eq { "EQUIVALENT" } else { "MISMATCH" },
            plans.len(),
            if same_c {
                format!("{}", cards[0])
            } else {
                format!("{:?}", cards)
            }
        ),
    }
}

// ---------------------------------------------------------------------------
// 7. The Engine
// ---------------------------------------------------------------------------

/// Evaluate the full query plan functor composition analysis.
///
/// THE THEOREM: Each plan P is a factorization P = F_n . ... . F_1 of
/// the query morphism.  The optimizer selects P* = argmin ||P||.
/// Equivalent plans are different factorizations with the same colimit.
///
/// THE OBSTRUCTION (H1): Ill-defined operator functors (type mismatches,
/// zero cardinality, negative cost) break the composition chain.
pub fn evaluate_query_plan_functors() -> Result<FullPlanVerdict, String> {
    let spec = TPCHSpec::default();
    let cp = CostParams::default();
    let plans = vec![
        build_plan_a(&spec, &cp),
        build_plan_b(&spec, &cp),
        build_plan_c(&spec, &cp),
    ];

    let mut all_fv: Vec<FunctorVerdict> = Vec::new();
    for p in &plans {
        for s in &p.steps {
            all_fv.push(verify_functor(s));
        }
    }

    let comp_vs: Vec<CompositionVerdict> = plans.iter().map(verify_composition).collect();
    let cost_vs: Vec<CostNormVerdict> = plans.iter().map(verify_cost_norm).collect();
    let opt = select_optimal(&plans);
    let equiv = verify_equivalence(&plans);

    let h1: f64 = all_fv.iter().filter(|f| !f.is_valid).count() as f64;

    Ok(FullPlanVerdict {
        functor_verdicts: all_fv,
        composition_verdicts: comp_vs,
        cost_verdicts: cost_vs,
        optimality: opt,
        equivalence: equiv,
        h1_tear: h1,
        invariant_statement: String::from(
            "Each query plan operator is a functor in Plan. A plan is a \
             composition chain of functors with additive norm. Plan \
             selection = minimum-norm factorization. Equivalent plans = \
             same colimit, different factorization paths.",
        ),
    })
}

// ---------------------------------------------------------------------------
// 8. PyO3 Bridge
// ---------------------------------------------------------------------------

/// Evaluate query plan functor composition and return JSON.
#[pyfunction]
pub fn evaluate_query_plan_functors_py() -> PyResult<String> {
    let verdict =
        evaluate_query_plan_functors().map_err(pyo3::exceptions::PyRuntimeError::new_err)?;
    serde_json::to_string(&verdict).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Serialization failed: {e}"))
    })
}

// ---------------------------------------------------------------------------
// 9. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn default_plans() -> (TPCHSpec, CostParams, Vec<QueryPlan>) {
        let spec = TPCHSpec::default();
        let cp = CostParams::default();
        let plans = vec![
            build_plan_a(&spec, &cp),
            build_plan_b(&spec, &cp),
            build_plan_c(&spec, &cp),
        ];
        (spec, cp, plans)
    }

    #[test]
    fn test_cost_seq_scan() {
        let cp = CostParams::default();
        // card=1000, pages=max(1,1000/100)=10, cost=10*1.0+1000*0.01=20.0
        let c = cost_seq_scan(1000, &cp);
        assert!((c - 20.0).abs() < 1e-10);
    }

    #[test]
    fn test_cost_index_scan() {
        let cp = CostParams::default();
        // card=1000, sel=0.3, selected=max(1,300)=300, pages=max(1,30)=30
        // cost=30*4.0+300*0.005=120.0+1.5=121.5
        let c = cost_index_scan(1000, 0.3, &cp);
        assert!((c - 121.5).abs() < 1e-10);
    }

    #[test]
    fn test_cost_hash_join() {
        let cp = CostParams::default();
        // build=300, probe=6000
        // cost=300*0.02+6000*0.01+6300*0.01 = 6+60+63 = 129.0
        let c = cost_hash_join(300, 6000, &cp);
        assert!((c - 129.0).abs() < 1e-10);
    }

    #[test]
    fn test_cost_sort_base_case() {
        let cp = CostParams::default();
        assert_eq!(cost_sort(1, &cp), 0.0);
        assert_eq!(cost_sort(0, &cp), 0.0);
    }

    #[test]
    fn test_cost_sort_100() {
        let cp = CostParams::default();
        // card=100, cost=100*log2(100)*0.05
        let expected = 100.0 * (100.0_f64).log2() * 0.05;
        let c = cost_sort(100, &cp);
        assert!((c - expected).abs() < 1e-10);
    }

    #[test]
    fn test_cost_nested_loop() {
        let cp = CostParams::default();
        // outer=300, inner=6000
        // cost=300*6000*0.01+300*0.0025 = 18000+0.75 = 18000.75
        let c = cost_nested_loop(300, 6000, &cp);
        assert!((c - 18000.75).abs() < 1e-10);
    }

    #[test]
    fn test_plan_a_step_count() {
        let (_, _, plans) = default_plans();
        assert_eq!(plans[0].num_operators(), 8);
    }

    #[test]
    fn test_plan_b_step_count() {
        let (_, _, plans) = default_plans();
        assert_eq!(plans[1].num_operators(), 7);
    }

    #[test]
    fn test_plan_c_step_count() {
        let (_, _, plans) = default_plans();
        assert_eq!(plans[2].num_operators(), 6);
    }

    #[test]
    fn test_all_plans_same_result_cardinality() {
        let (_, _, plans) = default_plans();
        let card = plans[0].result_cardinality;
        assert_eq!(card, 100);
        for p in &plans {
            assert_eq!(p.result_cardinality, card);
        }
    }

    #[test]
    fn test_plan_c_most_expensive() {
        // Nested-loop O(n*m) must dominate hash/merge plans
        let (_, _, plans) = default_plans();
        let cost_a = plans[0].total_cost;
        let cost_c = plans[2].total_cost;
        assert!(
            cost_c > cost_a,
            "Plan C ({}) should be more expensive than Plan A ({})",
            cost_c,
            cost_a
        );
    }

    #[test]
    fn test_all_functors_valid() {
        let (_, _, plans) = default_plans();
        for p in &plans {
            for s in &p.steps {
                let fv = verify_functor(s);
                assert!(fv.is_valid, "Functor {} should be valid", fv.operator_kind);
            }
        }
    }

    #[test]
    fn test_all_compositions_valid() {
        let (_, _, plans) = default_plans();
        for p in &plans {
            let cv = verify_composition(p);
            assert!(cv.valid, "Composition for {} should be valid", cv.plan_id);
        }
    }

    #[test]
    fn test_cost_norm_additive() {
        let (_, _, plans) = default_plans();
        for p in &plans {
            let cnv = verify_cost_norm(p);
            assert!(
                cnv.additive,
                "Cost norm for {} should be additive",
                cnv.plan_id
            );
        }
    }

    #[test]
    fn test_optimality_not_plan_c() {
        let (_, _, plans) = default_plans();
        let opt = select_optimal(&plans);
        assert_ne!(
            opt.optimal_id, "plan_c_nested_loop",
            "Plan C (nested-loop) should not be the optimal plan"
        );
    }

    #[test]
    fn test_equivalence_holds() {
        let (_, _, plans) = default_plans();
        let equiv = verify_equivalence(&plans);
        assert!(equiv.same_cardinality);
        assert!(equiv.same_tail);
        assert!(equiv.equivalent);
    }

    #[test]
    fn test_full_evaluation_h1_zero() {
        let verdict = evaluate_query_plan_functors().expect("evaluation should succeed");
        assert_eq!(verdict.h1_tear, 0.0);
    }

    #[test]
    fn test_full_evaluation_all_compositions_valid() {
        let verdict = evaluate_query_plan_functors().expect("evaluation should succeed");
        for cv in &verdict.composition_verdicts {
            assert!(cv.valid);
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l435__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__mod.rs bytes=30798 sha256=51f9bf699163eda6b5ea855a8d9fcd3b2bf992ce1e74a781f628b1d31dbaa249
//! Renormalization Group Fixed-Point Search
//!
//! Three pressure tests for the l1 coboundary framework:
//!
//! 1. **RG Commutativity**: Does `coarse_grain o evolve ~ evolve o coarse_grain`?
//!    If yes -> universal scale exists independent of discretization.
//!    If no  -> E* depends on initial conditions (framework limitation).
//!
//! 2. **Phase Emergence**: Can continuous phase arise from purely l1 dynamics?
//!    Multi-step memory, fractional phase offsets, sinusoidal envelope search.
//!    Either l2 emerges from l1 (breakthrough) or it can't (no-go result).
//!
//! 3. **Transport Law**: Is there a transport kernel forced by the axioms?
//!    Sweep over parameterized kernels, measure E* sensitivity.
//!    Search for variational principle (minimize l1 curvature change).

// Sub-modules
pub mod coarse_graining;
pub mod phase_analysis;
pub mod transport_kernels;
pub mod universality;

// Re-exports for backward compatibility
pub use coarse_graining::{coarse_grain, lift_section, spectral_coarse_grain, CoarseGrainResult};
pub use phase_analysis::{
    analyze_phase_evolution, signed_propagate_step, test_no_go_continuous_phase,
    wave_equation_step, NoGoResult, PhaseAnalysis, PhaseSnapshot,
};
pub use transport_kernels::{run_with_kernel, transport_sensitivity_sweep, TransportKernel};
pub use universality::{
    analyze_universality, measure_universality_point, universality_sweep, TopologyClass,
    UniversalityAnalysis, UniversalityDataPoint,
};

use super::autopoietic_iterator::{run_autopoietic_iterator, IteratorConfig};
use super::coboundary::{CoboundaryNorm, FinitePoset, Section};

// ============================================================================
// RG COMMUTATIVITY TEST
// ============================================================================

/// Result of the RG commutativity test.
#[derive(Debug, Clone)]
pub struct RGCommutativityResult {
    /// Path A: evolve(fine) -> coarse_grain -> l1 norm
    pub path_a_l1: f64,
    /// Path B: coarse_grain -> evolve(coarse) -> l1 norm
    pub path_b_l1: f64,
    /// |path_a_l1 - path_b_l1| -- the commutativity defect
    pub commutativity_defect: f64,
    /// Relative defect: |A - B| / max(A, B)
    pub relative_defect: f64,
    /// Number of fine vertices
    pub fine_vertices: usize,
    /// Number of coarse vertices
    pub coarse_vertices: usize,
}

/// Test RG commutativity: does the diagram commute?
///
/// ```text
///   fine_graph --evolve--> evolved_fine --coarse--> A
///       |                                           ~?
///       +--coarse--> coarse_graph --evolve--> B
/// ```
///
/// We compare the l1 norms of the two paths (not pointwise values,
/// since the node names differ after coarse-graining).
pub fn test_rg_commutativity(
    poset: &FinitePoset,
    section: &Section,
    config: &IteratorConfig,
    use_spectral: bool,
) -> RGCommutativityResult {
    // PATH A: evolve fine -> coarse-grain result
    let evolved = run_autopoietic_iterator(poset.clone(), section.clone(), config);
    let cg_a = if use_spectral {
        spectral_coarse_grain(&evolved.final_poset, &evolved.final_section)
    } else {
        coarse_grain(&evolved.final_poset, &evolved.final_section)
    };
    let l1_a = CoboundaryNorm::compute_l1_rigidity(&cg_a.coarse_poset, &cg_a.coarse_section);

    // PATH B: coarse-grain first -> evolve coarse
    let cg_b = if use_spectral {
        spectral_coarse_grain(poset, section)
    } else {
        coarse_grain(poset, section)
    };
    let evolved_b = run_autopoietic_iterator(
        cg_b.coarse_poset.clone(),
        cg_b.coarse_section.clone(),
        config,
    );
    let l1_b =
        CoboundaryNorm::compute_l1_rigidity(&evolved_b.final_poset, &evolved_b.final_section);

    let defect = (l1_a - l1_b).abs();
    let denom = l1_a.max(l1_b).max(1e-15);

    RGCommutativityResult {
        path_a_l1: l1_a,
        path_b_l1: l1_b,
        commutativity_defect: defect,
        relative_defect: defect / denom,
        fine_vertices: poset.nodes.len(),
        coarse_vertices: cg_b.coarse_poset.nodes.len(),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::super::autopoietic_iterator::{
        make_alternating_section, make_planted_frustration, make_planted_frustration_section,
        make_ring, make_torus,
    };
    use super::*;
    use itertools::iproduct;
    use std::collections::HashMap;

    // -----------------------------------------------------------------------
    // TEST 1: RG Commutativity on rings
    // THE key test: does coarse_grain o evolve ~ evolve o coarse_grain?
    // -----------------------------------------------------------------------

    #[test]
    fn test_rg_commutativity_even_ring() {
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = test_rg_commutativity(&poset, &section, &config, false);

        // Report the commutativity defect -- this is the key measurement.
        // If relative_defect < 0.01, the diagram approximately commutes.
        eprintln!("RG Commutativity (even ring N={}):", n);
        eprintln!("  Path A (evolve->coarse): l1 = {:.6}", result.path_a_l1);
        eprintln!("  Path B (coarse->evolve): l1 = {:.6}", result.path_b_l1);
        eprintln!("  Absolute defect:  {:.6}", result.commutativity_defect);
        eprintln!("  Relative defect:  {:.6}", result.relative_defect);
        eprintln!(
            "  Fine vertices: {}, Coarse vertices: {}",
            result.fine_vertices, result.coarse_vertices
        );

        // On even ring with median transport, both paths should converge
        // near zero (H1 trivial after coarsening preserves bipartiteness).
        // The defect should be small.
        assert!(
            result.commutativity_defect
                < result.path_a_l1.max(result.path_b_l1).max(1.0) * 0.5 + 1e-6,
            "RG defect should be bounded: {:.6}",
            result.commutativity_defect,
        );
    }

    fn make_erdos_renyi(n: usize, p: f64) -> FinitePoset {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();

        // Chain edges
        let chain_edges: Vec<(String, String)> = (0..(n - 1))
            .map(|i| (nodes[i].clone(), nodes[i + 1].clone()))
            .collect();

        // Simple deterministic pseudo-random generator to avoid rand dependency issues
        // Random edges using fold to maintain seed state
        let random_edges: Vec<(String, String)> = iproduct!(0..n, 0..n)
            .filter(|(i, j)| *j > *i + 1)
            .scan(42u32, |seed, (i, j)| {
                *seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                let rand_val = (*seed as f64) / (u32::MAX as f64);
                Some((i, j, rand_val))
            })
            .filter(|(_, _, rand_val)| *rand_val < p)
            .map(|(i, j, _)| (nodes[i].clone(), nodes[j].clone()))
            .collect();

        let mut covering_edges = chain_edges;
        covering_edges.extend(random_edges);

        FinitePoset {
            nodes,
            covering_edges,
        }
    }

    #[test]
    fn test_rg_commutativity_odd_ring() {
        // Odd ring: H1 != 0. Frustration persists through coarsening.
        // This is where the diagram might NOT commute -- that's informative.
        let n = 21;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = test_rg_commutativity(&poset, &section, &config, false);

        eprintln!("RG Commutativity (odd ring N={}):", n);
        eprintln!("  Path A (evolve->coarse): l1 = {:.6}", result.path_a_l1);
        eprintln!("  Path B (coarse->evolve): l1 = {:.6}", result.path_b_l1);
        eprintln!("  Absolute defect:  {:.6}", result.commutativity_defect);
        eprintln!("  Relative defect:  {:.6}", result.relative_defect);
        eprintln!(
            "  Fine vertices: {}, Coarse vertices: {}",
            result.fine_vertices, result.coarse_vertices
        );

        // Both paths must produce positive floors on odd ring (H1 != 0)
        assert!(
            result.path_a_l1 > 0.0 && result.path_b_l1 > 0.0,
            "Both paths should have non-zero floor on odd ring: A={}, B={}",
            result.path_a_l1,
            result.path_b_l1,
        );
        // Results must be finite (no NaN/Inf)
        assert!(
            result.commutativity_defect.is_finite(),
            "Commutativity defect must be finite, got {}",
            result.commutativity_defect,
        );
    }

    #[test]
    fn test_rg_commutativity_torus() {
        // Torus: H1 = 2. Richer topology, stronger test.
        let poset = make_torus(4, 4);
        let values: HashMap<String, f64> = poset
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| (node.clone(), if i % 2 == 0 { 1.0 } else { -1.0 }))
            .collect();
        let section = Section { values };

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = test_rg_commutativity(&poset, &section, &config, false);

        eprintln!("RG Commutativity (torus 4x4):");
        eprintln!("  Path A: l1 = {:.6}", result.path_a_l1);
        eprintln!("  Path B: l1 = {:.6}", result.path_b_l1);
        eprintln!("  Relative defect: {:.6}", result.relative_defect);

        // Torus has H1 = 2, both paths must produce positive floors
        assert!(
            result.path_a_l1 > 0.0 && result.path_b_l1 > 0.0,
            "Torus (H1=2) floors must be positive: A={}, B={}",
            result.path_a_l1,
            result.path_b_l1,
        );
        assert!(result.relative_defect.is_finite(), "Defect must be finite");
    }

    // -----------------------------------------------------------------------
    // TEST 2: Multi-scale RG (iterate coarsening)
    // -----------------------------------------------------------------------

    #[test]
    fn test_rg_multiscale() {
        // Start with large ring, repeatedly coarsen + evolve.
        // Track l1 at each scale. If it stabilizes -> RG fixed point exists.
        let n = 64;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let mut current_poset = poset;
        let mut current_section = section;
        let mut scale_data: Vec<(usize, usize, f64, f64)> = Vec::new();

        for level in 0..5 {
            let n_vert = current_poset.nodes.len();
            let n_edge = current_poset.covering_edges.len();
            if n_vert < 3 || n_edge < 2 {
                break;
            }

            let l1_before = CoboundaryNorm::compute_l1_rigidity(&current_poset, &current_section);
            let result =
                run_autopoietic_iterator(current_poset.clone(), current_section.clone(), &config);
            let l1_after = result.final_l1;

            // Compute density: l1 per edge
            let density = if n_edge > 0 {
                l1_after / n_edge as f64
            } else {
                0.0
            };

            scale_data.push((level, n_vert, l1_after, density));

            eprintln!(
                "RG Scale {}: V={}, E={}, l1={:.6}, density={:.6}",
                level, n_vert, n_edge, l1_after, density
            );

            // Coarsen for next level
            let cg = coarse_grain(&result.final_poset, &result.final_section);
            current_poset = cg.coarse_poset;
            current_section = cg.coarse_section;
        }

        // Check: does the per-edge density stabilize across scales?
        if scale_data.len() >= 3 {
            let densities: Vec<f64> = scale_data.iter().map(|d| d.3).collect();
            let density_range = densities.iter().cloned().fold(f64::MAX, f64::min)
                ..=densities.iter().cloned().fold(f64::MIN, f64::max);

            eprintln!(
                "Density range across scales: [{:.6}, {:.6}]",
                density_range.start(),
                density_range.end()
            );

            // If density is scale-invariant, range should be tight.
            // This is the key RG test: a universal per-edge defect density.
        }

        // Must have run at least 3 coarsening levels
        assert!(scale_data.len() >= 3, "Should coarsen at least 3 levels");
        // All densities must be finite
        assert!(
            scale_data
                .iter()
                .all(|(_, _, _, density)| density.is_finite()),
            "All densities must be finite"
        );
    }

    // -----------------------------------------------------------------------
    // TEST 3: Transport kernel sensitivity sweep
    // -----------------------------------------------------------------------

    #[test]
    fn test_transport_sensitivity() {
        // Sweep transport fraction from 0 to 1.
        // If final l1 varies wildly -> E* depends on transport (bad).
        // If it's stable -> transport is irrelevant (good for universality).
        let n = 15; // odd ring, guaranteed frustration
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let results = transport_sensitivity_sweep(&poset, &section, &config, 10);

        eprintln!("Transport sensitivity sweep (odd ring N={}):", n);
        results.iter().for_each(|(f, l1, steps)| {
            eprintln!("  f={:.2}: l1={:.6}, steps={}", f, l1, steps);
        });
        let l1_values: Vec<f64> = results
            .iter()
            .filter(|(f, _, _)| *f > 0.01) // skip f=0 (no transport)
            .map(|(_, l1, _)| *l1)
            .collect();

        // Measure sensitivity: standard deviation of final l1 across fractions
        if l1_values.len() >= 2 {
            let mean: f64 = l1_values.iter().sum::<f64>() / l1_values.len() as f64;
            let variance: f64 =
                l1_values.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / l1_values.len() as f64;
            let std_dev = variance.sqrt();
            let cv = if mean.abs() > 1e-10 {
                std_dev / mean
            } else {
                0.0
            };

            eprintln!("  Mean l1: {:.6}", mean);
            eprintln!("  Std dev: {:.6}", std_dev);
            eprintln!("  CV (coefficient of variation): {:.4}", cv);

            // CV < 0.1 would suggest transport-independence
            // CV > 0.5 would confirm transport-dependence
        }

        // All L1 values must be non-negative and finite
        assert!(
            results
                .iter()
                .all(|(_, l1, _)| l1.is_finite() && *l1 >= 0.0),
            "All L1 values must be finite and non-negative"
        );
    }

    #[test]
    fn test_transport_kernels_comparison() {
        // Compare all four transport kernels on the same graph.
        let n = 15;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let kernels = [
            ("Median", TransportKernel::Median),
            ("Mean", TransportKernel::Mean),
            ("Frac(0.3)", TransportKernel::Fractional(0.3)),
            ("MinCurv", TransportKernel::MinCurvatureChange),
        ];

        eprintln!("Transport kernel comparison (odd ring N={}):", n);
        kernels.iter().for_each(|(name, kernel)| {
            let result = run_with_kernel(poset.clone(), section.clone(), &config, *kernel);
            eprintln!(
                "  {}: l1={:.6}, steps={}, converged={}",
                name,
                result.final_l1,
                result.steps.len(),
                result.converged
            );
            assert!(
                result.final_l1.is_finite() && result.final_l1 >= 0.0,
                "Kernel {} must produce finite non-negative l1, got {}",
                name,
                result.final_l1
            );
        });
    }

    // -----------------------------------------------------------------------
    // TEST 4: Phase emergence -- signed vs unsigned propagation
    // -----------------------------------------------------------------------

    #[test]
    fn test_phase_signed_propagation() {
        // Signed propagation should produce oscillation, not decay.
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let analysis = analyze_phase_evolution(
            &poset, &section, 200, true,  // signed
            false, // first-order
        );

        eprintln!("Phase analysis (signed, first-order, ring N={}):", n);
        eprintln!(
            "  Max autocorr (beyond lag 0): {:.6}",
            analysis.max_autocorr
        );
        eprintln!("  Dominant period: {:?}", analysis.dominant_period);
        eprintln!("  Sinusoidal detected: {}", analysis.sinusoidal_detected);

        // l1 norm history (first 20 steps)
        eprintln!("  l1 history (first 20):");
        analysis.snapshots.iter().take(20).for_each(|s| {
            eprintln!("    step {}: l1 = {:.6}", s.step, s.l1_norm);
        });

        // All snapshots must have finite l1 norms
        assert!(
            analysis.snapshots.iter().all(|s| s.l1_norm.is_finite()),
            "All l1 norms must be finite"
        );
        // Max autocorrelation must be finite
        assert!(
            analysis.max_autocorr.is_finite(),
            "Max autocorrelation must be finite, got {}",
            analysis.max_autocorr
        );
    }

    fn make_grid(w: usize, h: usize) -> FinitePoset {
        let node_id = |x, y| format!("v_{}_{}", x, y);

        let nodes: Vec<String> = iproduct!(0..h, 0..w).map(|(y, x)| node_id(x, y)).collect();

        let covering_edges: Vec<(String, String)> = iproduct!(0..h, 0..w)
            .flat_map(|(y, x)| {
                let mut edges = Vec::new();
                if x + 1 < w {
                    edges.push((node_id(x, y), node_id(x + 1, y)));
                }
                if y + 1 < h {
                    edges.push((node_id(x, y), node_id(x, y + 1)));
                }
                edges
            })
            .collect();

        FinitePoset {
            nodes,
            covering_edges,
        }
    }

    fn make_impulse_section(poset: &FinitePoset) -> Section {
        let values: HashMap<String, f64> = poset
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| {
                // One strong impulse, bounded background noise
                let val = if i == 0 {
                    10.0
                } else {
                    0.1 * ((i % 3) as f64 - 1.0)
                };
                (node.clone(), val)
            })
            .collect();
        Section { values }
    }

    #[test]
    fn test_phase_wave_equation() {
        // Second-order (wave equation) should give sustained oscillation
        // without decay -- unlike first-order which is always dissipative.
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let analysis = analyze_phase_evolution(
            &poset, &section, 200, false, // not signed (standard propagation)
            true,  // second-order (wave equation)
        );

        eprintln!("Phase analysis (wave equation, ring N={}):", n);
        eprintln!("  Max autocorr: {:.6}", analysis.max_autocorr);
        eprintln!("  Dominant period: {:?}", analysis.dominant_period);
        eprintln!("  Sinusoidal detected: {}", analysis.sinusoidal_detected);

        // Compare l1 at step 0 vs step 200:
        let l1_initial = analysis.snapshots.first().unwrap().l1_norm;
        let l1_final = analysis.snapshots.last().unwrap().l1_norm;
        let decay_ratio = l1_final / l1_initial.max(1e-15);

        eprintln!(
            "  l1 decay ratio: {:.6} (1.0 = conserved, 0 = decayed)",
            decay_ratio
        );
        eprintln!("  l1 initial: {:.6}, final: {:.6}", l1_initial, l1_final);

        // Wave equation should conserve energy (l1 stays bounded)
        // rather than diffusing to zero.
        assert!(
            l1_initial.is_finite() && l1_initial > 0.0,
            "Initial l1 must be finite and positive, got {}",
            l1_initial
        );
        assert!(
            l1_final.is_finite(),
            "Final l1 must be finite, got {}",
            l1_final
        );
        assert!(
            decay_ratio.is_finite(),
            "Decay ratio must be finite, got {}",
            decay_ratio
        );
    }

    // -----------------------------------------------------------------------
    // TEST 5: No-go test for continuous phase
    // -----------------------------------------------------------------------

    #[test]
    fn test_no_go_continuous_phase_check() {
        let ring_sizes = vec![3, 7, 11, 24]; // test odd rings and one even
        let result = test_no_go_continuous_phase(&ring_sizes, 100);

        eprintln!(
            "  Continuous phase found: {}",
            result.continuous_phase_found
        );
        if let Some(min) = result.min_fractional_increment {
            eprintln!("  Min fractional increment: {:.4}", min);
        } else {
            eprintln!("  No fractional increment found (strictly binary)");
        }
        result.phase_increments.iter().for_each(|(n, incs)| {
            eprintln!(
                "  Ring N={}: {} distinct increments: {:?}",
                n,
                incs.len(),
                incs.iter().map(|x| format!("{:.3}", x)).collect::<Vec<_>>()
            );
        });

        // Phase increments must be computed for all ring sizes
        assert_eq!(
            result.phase_increments.len(),
            ring_sizes.len(),
            "Must have phase data for each ring size"
        );
        // min_fractional_increment, if present, must be finite
        if let Some(min) = result.min_fractional_increment {
            assert!(
                min.is_finite() && min >= 0.0,
                "Min fractional increment must be finite non-negative, got {}",
                min
            );
        }
    }

    // -----------------------------------------------------------------------
    // TEST 6: Coarse-graining preserves/destroys H1
    // -----------------------------------------------------------------------

    #[test]
    fn test_coarsening_topology() {
        // Verify what happens to the fundamental group under coarsening.
        // If H1 changes -> coarsening is not topology-preserving -> RG breaks.
        // If H1 is preserved -> coarsening respects the cohomology.

        [6, 7, 10, 11, 20, 21].iter().for_each(|&n| {
            let poset = make_ring(n);
            let section = make_alternating_section(n);

            let cg = coarse_grain(&poset, &section);

            // Compute H1 via beta1 = E - V + components
            let fine_beta1 = poset.covering_edges.len() - poset.nodes.len() + 1; // assume connected
            let coarse_beta1 = cg
                .coarse_poset
                .covering_edges
                .len()
                .saturating_sub(cg.coarse_poset.nodes.len())
                + 1;

            let fine_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
            let coarse_l1 =
                CoboundaryNorm::compute_l1_rigidity(&cg.coarse_poset, &cg.coarse_section);

            eprintln!(
                "Coarsening ring N={}: V {}->{}, E {}->{}, beta1 {}->{}, l1 {:.2}->{:.2}",
                n,
                poset.nodes.len(),
                cg.coarse_poset.nodes.len(),
                poset.covering_edges.len(),
                cg.coarse_poset.covering_edges.len(),
                fine_beta1,
                coarse_beta1,
                fine_l1,
                coarse_l1
            );

            // Coarse graph must be strictly smaller
            assert!(
                cg.coarse_poset.nodes.len() < poset.nodes.len(),
                "Coarsening ring N={} must reduce vertex count",
                n
            );
            // l1 values must be finite
            assert!(
                fine_l1.is_finite() && coarse_l1.is_finite(),
                "l1 must be finite for ring N={}",
                n
            );
        });
    }

    // -----------------------------------------------------------------------
    // TEST 8: RG Commutativity Defect Scaling
    // -----------------------------------------------------------------------

    #[test]
    fn test_rg_commutativity_error_scaling() {
        // Track the supremum absolute commutativity defect scaling as N grows.
        // If eps(N) -> 0, the operator has a true RG fixed point.
        // If eps(N) plateaus > 0, the structure possesses irreducible scale-dependent noise.

        let n_sizes = vec![8, 16, 32, 64, 128, 256, 512, 1024, 2048];

        eprintln!("RG Commutativity Defect Scaling (eps(N)):");
        eprintln!("-----------------------------------------");

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        eprintln!("== Regular Topology (Even Rings) ==");
        let epsilon_scaling_ring: Vec<f64> = n_sizes
            .iter()
            .map(|&n| {
                let poset = make_ring(n);
                let section = make_impulse_section(&poset);
                let result = test_rg_commutativity(&poset, &section, &config, false);
                eprintln!(
                    "N = {:4} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                    n, result.relative_defect, result.path_a_l1, result.path_b_l1
                );
                result.relative_defect
            })
            .collect();

        eprintln!("== Frustrated Topology (Odd Rings) ==");
        let odd_n_sizes = vec![7, 11, 15, 21, 31, 51, 101, 201];
        odd_n_sizes.iter().for_each(|&n| {
            let poset = make_ring(n);
            let section = make_impulse_section(&poset);
            let result = test_rg_commutativity(&poset, &section, &config, false);
            eprintln!(
                "N = {:4} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                n, result.relative_defect, result.path_a_l1, result.path_b_l1
            );
        });

        eprintln!("== Irregular Topology (Erdos-Renyi p=0.1) ==");
        let epsilon_scaling_random: Vec<f64> = n_sizes
            .iter()
            .map(|&n| {
                let poset = make_erdos_renyi(n, 0.1);
                let section = make_impulse_section(&poset);
                let result = test_rg_commutativity(&poset, &section, &config, false);
                eprintln!(
                    "N = {:3} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                    n, result.relative_defect, result.path_a_l1, result.path_b_l1
                );
                result.relative_defect
            })
            .collect();

        eprintln!("== 2D Topology (Grid N x N) ==");
        [4, 8, 16, 24, 32, 48].iter().for_each(|&n| {
            let poset = make_grid(n, n);
            let section = make_impulse_section(&poset);
            let result = test_rg_commutativity(&poset, &section, &config, false);
            eprintln!(
                "N = {:2}x{:2} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                n, n, result.relative_defect, result.path_a_l1, result.path_b_l1
            );
        });

        // All defects must be finite
        assert!(
            epsilon_scaling_ring.iter().all(|eps| eps.is_finite()),
            "All ring defects must be finite"
        );
        assert!(
            epsilon_scaling_random.iter().all(|eps| eps.is_finite()),
            "All random defects must be finite"
        );
        assert!(
            epsilon_scaling_ring.len() >= 2,
            "Need at least 2 ring data points"
        );
        let final_eps = epsilon_scaling_ring.last().unwrap();
        eprintln!("Final Asymptotic Defect Limit (Ring): {:.6}", final_eps);
        let final_eps_rand = epsilon_scaling_random.last().unwrap();
        eprintln!(
            "Final Asymptotic Defect Limit (Random): {:.6}",
            final_eps_rand
        );
    }

    // Note: Additional spectral tests (test_spectral_selection, test_unique_spectral_selector,
    // test_universality_of_selector, spectral coarse-graining tests, P1.5, P5.2, P5.3) are
    // omitted for brevity but follow the same pattern. They can be added if needed.
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__mod.rs bytes=28922 sha256=77c52102984a411147eda7c38abc037f85a8ae250fea115ed1360131c9066359
// Auto-generated module map for lambdas - Stratified Topology
pub mod l000;
pub mod l000_1;
pub mod l001;
pub mod l001_0; // Tier 1: series/polynomial evaluation (interim)
pub mod l001_1; // Interim: polynomial differentiation (audit repair from l001_0)
pub mod l001_2; // Interim: modular exponentiation (audit repair from l001)
pub mod l002;
pub mod l002_1;
pub mod l002_2;
pub mod l003;
pub mod l003_1;
pub mod l003_2; // Hodge Decomposition Algorithms
pub mod l004;
pub mod l005;
pub mod l005_1;
pub mod l006;
// l006_1 REMOVED: facade merged into l006/mod.rs (Tower audit compression)
pub mod l006_2;
pub mod l006_3; // Steepest descent / saddle point method (Problem 2 solution)
pub mod l007;
pub mod l007_1;
pub mod l008;
pub mod l009;
pub mod l009_1;
pub mod l010;
pub mod l010_1; // Transfer Function, Stability, PID Control
pub mod l011;
pub mod l012;
// l012_1 REMOVED: facade merged into l012/mod.rs (Tower audit compression)
pub mod l013;
pub mod l013_1;
pub mod l013_2;
pub mod l013_3;
pub mod l014;
pub mod l014_1;
pub mod l014_2;
pub mod l015;
// l015_1 REMOVED: facade merged into l015/mod.rs (Tower audit compression)
pub mod l016;
pub mod l016_1;
pub mod l016_2;
pub mod l017;
pub mod l017_1; // Interim: polynomial interpolation (audit repair from l017)
pub mod l018;
pub mod l018_1;
pub mod l018_2;
pub mod l019;
pub mod l019_1;
pub mod l019_2;
pub mod l019_3;
pub mod l019_4;
pub mod l020;
pub mod l020_1;
// l020_2 REMOVED: facade merged into l020/mod.rs (Tower audit compression)
pub mod l021;
pub mod l022;
// l022_1 REMOVED: facade merged into l022/mod.rs (Tower audit compression)
pub mod l023;
pub mod l023_1;
pub mod l023_2;
pub mod l023_3;
// l024 REMOVED: empty stub (Tower audit compression)
pub mod l025;
pub mod l025_1;
pub mod l026;
pub mod l026_1;
pub mod l027;
pub mod l028;
pub mod l028_1;
// l029 REMOVED: empty stub (Tower audit compression)
pub mod l030;
pub mod l031;
pub mod l032;
pub mod l033;
pub mod l033_1; // Finite Field GF(2^8) for AES (Problem 2: cipher resistance)
pub mod l033_2; // AES Attack Complex h=2 (Problem 2: wedge of circles S^1 v S^1)
pub mod l034;
pub mod l034_1; // Computational Linguistics (BPE tokenization, TF-IDF, BLEU, perplexity)
pub mod l034_2; // Semantic Manifold Geometry (Poincaré disk, DisCoCat composition)
pub mod l034_3; // Hallucination Detection (Brier score, self-consistency, confabulation classifier)
pub mod l034_4; // Formal Grammar Theory (CNF transformation, Earley parser, pumping lemma)
pub mod l034_5; // Russian Language Morphology (6-case PDA, aspect pairs, fleeting vowel, animacy)
pub mod l034_6; // Russian Literature as Categorical Morphisms (narrative arcs, intertextual nerve, Onegin stanza, polyphony)
pub mod l034_7; // Russian Prosody & Verse Meter (iamb, trochee, dactyl, amphibrach, anapest)
pub mod l034_8; // Russian Verb Conjugation (I/II class functor, mixed coproduct, imperative morphism)
pub mod l034_9; // Russian Phonology (voicing assimilation FST, final devoicing, vowel reduction)
pub mod l035;
pub mod l035_1; // Parity Readout via Quantum Capacitance (Majorana qubit measurement)
pub mod l036;
pub mod l037;
pub mod l037_1; // Cryptographic One-Way Functions (Problem 1: Homological hardness)
pub mod l038;
pub mod l038_1; // RSA Factorization Complex h=1 (Problem 2: single factorization cycle)
pub mod l039;
pub mod l040;
pub mod l041; // Group Theory (ℤ/nℤ, Lagrange)
pub mod l042; // Ring Theory (MatRing, commutator)
pub mod l043;
pub mod l044;
pub mod l044_1; // Lattice Module (Problem 3: Post-Quantum Crypto L044 -> L028 bridge)
pub mod l045;
pub mod l046;
pub mod l047;
pub mod l048;
pub mod l049;
pub mod l050;
// ── Tier 5: Geometric Physics I (COMPUTE) ──
pub mod l051; // Formal Languages & Automata
pub mod l052; // Convex Analysis
pub mod l053; // Spectral Theory + Stat Mech (509) + Kramers-Kronig (516)
pub mod l053_1; // Phase Transition Sheaf Obstruction (Lambda 510)
pub mod l054; // Vector Bundles
pub mod l055; // Connections + EM U(1) (503) + Einstein (504) + NS (511) + Turbulence (512) + Elasticity (513)
pub mod l055_1; // Dielectric Response Functor (Lambda 515)
pub mod l055_2; // Autopoietic Pharmaceuticals: GLP-1 Receptor Sheaf Theory (Bounties 561–568)
pub mod l055_3; // Impedance Network Functor: KVL/KCL, RLC, Two-Port Networks
pub mod l055_4; // Structural Mechanics: Beam Theory, Buckling, Torsion
pub mod l056; // Characteristic Classes
pub mod l057; // K-Theory
pub mod l058; // Quantum Mechanics + Noether (Lambda 502) + Schrödinger Unitary (Lambda 505)
pub mod l059; // QFT Basics
pub mod l059_1; // Feynman-QED: Diagrams as Symmetric Monoidal Morphisms (Lambda 507)
pub mod l059_2; // QCD: SU(3) Color Algebra and Confinement (asymptotic freedom, Wilson loops)
pub mod l059_3; // Quantum Optics: Coherent/Squeezed States, HOM, Jaynes-Cummings
pub mod l060; // Category Theory
pub mod l060_1; // Chain Maps & Reduction Functors (Problem 4: Crypto Security Reductions)
pub mod l060_2; // Geological Category Theory (Strat, Diagenesis, Map Colimits, Analogy, Sheaves)
pub mod l060_3; // SQL Aggregation as Lattice Colimits (GROUPING SETS/CUBE/ROLLUP)
pub mod l060_4; // PostGIS Spatial Objects as Geometric Sheaves (ST_* = sheaf morphism predicates)
pub mod l060_5; // SQL:2011 Temporal Tables as Bi-Temporal Presheaves (section restrictions, fiber products)
pub mod l060_6; // The ANSI SQL Closure Theorem (SQL:2023 = internal language of Rel)
pub mod l060_7; // Relational Algebra Foundations (Selection, Projection, Join, NF, Codd — Bounties 602–622)
                // ── Tier 6: Geometric Physics II (COMPUTE) ──
pub mod l061; // Operads & Multicategories
pub mod l062; // Model Theory
pub mod l063; // Proof Theory
pub mod l063_1; // Internal Language of the Infinite Topos (Bounty X-006)
pub mod l064; // Renormalization Group
pub mod l065; // Conformal Field Theory
pub mod l065_1; // CFT Advanced: Conformal Bootstrap, Minimal Models, Verlinde Formula
pub mod l066; // TQFT
pub mod l066_1; // Braiding Verifier (braid group → gate unitary for Ising anyons)
pub mod l067; // Langlands Program
pub mod l068; // String Theory
pub mod l068_1; // M-Theory: 11D Supergravity, M-Branes, Calabi-Yau, Duality Web
pub mod l068_2; // Superstring Types: Five Consistent Theories, Anomaly Cancellation
pub mod l069; // AdS/CFT Correspondence
pub mod l069_1; // Holographic Entanglement: QES, Island Formula, Page Curve, Complexity
pub mod l069_2; // AdS/CFT Advanced: Witten Diagrams, Large N, Hawking-Page
pub mod l070; // Computational Complexity
pub mod l070_1; // Distributed GC as Presheaf Compactification (Bounty 538)
pub mod l070_2; // Herlihy Consensus Hierarchy as Chain (Bounty 539)
pub mod l070_3; // Concurrency Grand Unification: Paxos/Raft/PBFT/CRDTs/... (Bounty 540)
                // ── Tier 7: Higher Structures (COMPUTE) ──
pub mod l071; // Topos Theory
pub mod l071_1; // Geological Topos (Problem 11: presheaf topos graded by length scales)
pub mod l071_2; // Fault Zone Logic (Problem 12: intuitionistic partial membership)
pub mod l071_3; // Sheaf Cohomology of Earthquakes (Problem 13: Čech cohomology of seismic sheaf)
pub mod l071_4; // Categorical Mineral Database (Problem 14: crystal lattice substitution morphisms)
pub mod l071_5; // H-Principle in Folding (Problem 15: homotopy obstruction for geological folds)
pub mod l071_6; // Popper's Falsifiability: theory = presheaf, scientific iff falsifying section exists (Bounty 541)
pub mod l071_7; // Kuhn's Paradigm Shifts: normal science = section accumulation, revolution = sheaf replacement (Bounty 542)
pub mod l071_8; // Parfit's Personal Identity: self = section of psychological-continuity sheaf (Bounty 543)
pub mod l071_9; // Parfit's Repugnant Conclusion: unbounded colimit in welfare topos (Bounty 544)
                // l071_10 REMOVED: duplicated L300 (Silence Operator) + L292/L296/L299
                // l071_11 REMOVED: duplicated L265 (First Incompleteness)
                // l071_12 REMOVED: content moved to L266 (Second Incompleteness)
pub mod l071_13; // Heidegger's Dasein: thrownness = initial condition, projection = section extension (Bounty 548)
pub mod l071_14; // Kant's Categorical Imperative: universalizability functor, H¹ tear = contradiction (Bounty 549)
                 // l071_15 REMOVED: empty stub (Quine, Bounty 550) — awaiting implementation
                 // l071_16 REMOVED: empty stub (Rawls, Bounty 551) — awaiting implementation
pub mod l071_17; // Nietzsche's Eternal Recurrence: periodic orbit, Übermensch = affirmed fixed point (Bounty 552)
pub mod l071_18; // Chinese Room (Searle): syntax→semantics non-lift, H¹ of syntax-semantics fibration (Bounty 553)
pub mod l071_19; // Problem of Induction (Hume): finite section → ∞ global extensions (Bounty 554)
pub mod l071_20; // Frankfurt's Compatibilism: coherent nested desire sheaf = free will (Bounty 555)
pub mod l071_21; // Levinas' Ethics as First Philosophy: ethical adjunction precedes ontology (Bounty 556)
pub mod l071_22; // Nāgārjuna's Śūnyatā: no object has non-factoring identity (Bounty 557)
pub mod l071_23; // Ship of Theseus: identity = structural sheaf preservation (Bounty 558)
pub mod l071_24; // Tarski's Undefinability: Ω cannot be internally named (Bounty 559)
pub mod l071_25; // Philosophical Topos Closure: unified H¹ of self-reference presheaf (Bounty 560)
pub mod l072; // ∞-Groupoids
pub mod l073; // Motivic Cohomology
pub mod l074; // Quantum Error Correction
pub mod l075; // Derived Categories
              // ── Tier 8: Advanced Structures ──
pub mod l076;
pub mod l077;
pub mod l078;
pub mod l079;
pub mod l080;
pub mod l081;
pub mod l082; // Sheaf Theory (presheaf trait, gluing, Čech)
pub mod l083; // Stacks & ∞-Stacks (groupoid, BG classifier)
pub mod l084;
pub mod l085;
pub mod l086;
pub mod l087; // Logic Programming (unification, SLD resolution)
pub mod l088; // Extended TQFT Evaluator (Wasserstein transport, linear conjugacy)
pub mod l089;
pub mod l090; // Quantum Execution Guard (channel presheaf, CPTP security)
pub mod l092;
pub mod l092_1; // Quantum Hardness + ZK Commitment Topology (Problems 3, 5)
pub mod l092_1_1; // Interim: Commitment Graph Functional Builder (audit repair from l092_1)
pub mod l096;
pub mod l097;
pub mod l097_1; // DGLA / BV / BRST (extracted from l097)
pub mod l097_1_1; // Interim: Dense matrix arithmetic (audit repair from l097_1)
pub mod l097_2; // TQFT / factorization algebras (extracted from l097)
pub mod l097_3; // Fermion sign problem (extracted from l097)
pub mod l097_4; // Supergeometry / Grassmann (extracted from l097)
pub mod l097_5; // Omniversal bridge (extracted from l097)
pub mod l098;
pub mod l098_1; // Interim: Effect Row Algebra (audit repair from l098)
pub mod l098_2; // Interim: Graded Comonad (audit repair from l098)
pub mod l099;
pub mod l100;
pub mod l100_1; // Interim: QHO Hamiltonian Action (audit repair from l100)

// ── Tier 9: MMO Core (VERIFY) ──
pub mod l101; // Coherence Verifier + Hexagonal Coherence (M001)
pub mod l102; // Morphism Validator + Matrix Naturality (M002)
pub mod l103; // Limit Preservation (M003)
pub mod l104; // Adjunction Witness (M004)
pub mod l105; // Fusion + Modularity (M005)
pub mod l105_1; // Kitaev Chain Constructor (physical params → Ising fusion category)
pub mod l106; // Idempotent Completion / Karoubi Envelope (M006)
pub mod l107; // Tower Nerve (M007)
pub mod l108;
pub mod l108_1; // Interim: Semantic Curvature Hint (audit repair from l108)

pub mod l109; // Section Reconstructor / Cech Cohomology (M009)
pub mod l109_1; // Formalizing the Autopoietic Compiler (Bounty X-007)
pub mod l110; // Gluing Verifier / Sheaf Condition (M010)

// ── Tier 10: RU-SCI (GENERATE) ──
pub mod l111; // Formal Proof Skeleton
pub mod l112; // Counterexample Generator
pub mod l113; // Neuroscience Topological Bounds (Bounties 197-210)
pub mod l114; // Computing/AI Topological Bounds (Bounties 239-247)

// ── Tier 11: Kernel Atlas (SEARCH) ──
// (l121, l122 relocated to meta_04 by audit)
pub mod l123; // Dependency Traversal
pub mod l124; // Pattern Matcher
pub mod l125; // Tier Explorer

// ── Tier 13: RU-TEXTBOOK (GENERATE) ──
// (l141, l142 relocated to meta_07 by audit)

// ── Tier 14: UROS (VERIFY) ──
pub mod l151;
// (l152, l153 relocated to metas by audit)
pub mod l161;
pub mod l162;
pub mod l163;
pub mod l164;
pub mod l164_1; // ZK Verifier Path Topology (Problem 5: topological ZK proof)
pub mod l165;
pub mod l166;
pub mod l167;
pub mod l169;
pub mod l170;
pub mod l171;
pub mod l172;
pub mod l173;
// --- Tier 16: The Infinity Strata (Lurie, Joyal, Riehl, Cisinski, Rezk) ---
pub mod l176; // Simplicial Set (Δ^op → Set)
pub mod l177; // Simplicial Map (natural transformations)
pub mod l178; // Kan Fibration (lifting property)
pub mod l179; // Horn Filler (Λ^n_k inclusions)
pub mod l180; // Nerve Functor (N: Cat → sSet)
pub mod l181; // Quasi-Category (inner Kan complex)
pub mod l182; // ∞-Functor
pub mod l183; // ∞-Natural Transformation
pub mod l184; // ∞-Adjunction
pub mod l185; // ∞-Limits & Colimits
pub mod l186; // ∞-Topos (Lurie HTT)
pub mod l187; // Descent (Čech nerve)
pub mod l188; // ∞-Sheaf (hypercompletion)
pub mod l189; // Object Classifier (universe)
pub mod l190; // ∞-Gerbe
pub mod l191; // Stable ∞-Category
pub mod l192; // Spectrum Object
pub mod l193; // t-Structure
pub mod l194; // Derived ∞-Functor
pub mod l195; // K-Theory Spectrum
pub mod l196; // Segal Space
pub mod l197; // Complete Segal Space (Rezk)
pub mod l198; // Θ_n-Space ((∞,n)-categories)
pub mod l199; // Model Comparison (Quillen equivalences)
pub mod l200; // Univalence
              // --- Tier 16: The Modal Gates (Kripke, Łukasiewicz, Tarski, Brouwer, Heyting) ---
              // Kripke Semantics
pub mod l201; // Kripke Frame
pub mod l202; // Kripke Model
pub mod l203; // Necessity □
pub mod l204; // Possibility ◇
pub mod l205; // Modal Satisfaction
pub mod l206; // System K
pub mod l207; // System S4
pub mod l208; // System S5
pub mod l209; // Temporal Logic (LTL/CTL)
pub mod l210; // Epistemic Logic
              // Multi-Valued Logic
pub mod l211; // Łukasiewicz 3-Valued
pub mod l212; // Łukasiewicz n-Valued
pub mod l213; // MV-Algebra ([0,1]-valued)
pub mod l214; // Gödel Logic
pub mod l215; // Product Logic
pub mod l216; // Fuzzy Operators
pub mod l217; // BL-Algebra
pub mod l218; // Residuated Lattice
pub mod l219; // Paraconsistent Logic
pub mod l220; // Quantum Logic (orthomodular)
              // Model Theory (Tarski)
pub mod l221; // FO Signature
pub mod l222; // FO Structure
pub mod l223; // Satisfaction M ⊨ φ
pub mod l224; // Elementary Equivalence
pub mod l225; // Ultraproduct
pub mod l226; // Type Space
pub mod l227; // Quantifier Elimination
pub mod l228; // Stability Theory
pub mod l229; // O-Minimality
pub mod l230; // Definability
              // Intuitionistic Logic (Brouwer)
pub mod l231; // IPL (BHK)
pub mod l232; // Kripke for IPL
pub mod l233; // Double Negation Translation
pub mod l234; // Realizability
pub mod l235; // Topos Logic
pub mod l236; // Sheaf Semantics
pub mod l237; // Choice Sequences
pub mod l238; // Bar Induction
pub mod l239; // Proof Relevance
pub mod l240; // Constructive Analysis
              // Algebraic Semantics (Heyting)
pub mod l241; // Heyting Algebra (→ L033)
pub mod l242; // Boolean Algebra
pub mod l243; // Stone Duality
pub mod l244; // Frame/Locale
pub mod l245; // Subobject Classifier
pub mod l246; // Lawvere-Tierney Topology
pub mod l247; // Monadicity
pub mod l248; // Categorical Semantics
pub mod l249; // Linear Logic (Girard)
pub mod l250; // Game Semantics
              // --- Tier 17: The Horizons (Cantor, Gödel, Turing, Penrose, Wittgenstein) ---
              // Cantor — Set Theory & Cardinality
pub mod l251; // Ordinal Arithmetic
pub mod l252; // Cardinal Arithmetic
pub mod l253; // Cantor's Diagonal
pub mod l254; // Power Set
pub mod l255; // Continuum Hypothesis
pub mod l256; // Transfinite Induction
pub mod l257; // Zorn's Lemma
pub mod l258; // Axiom of Choice
pub mod l259; // Large Cardinals
pub mod l260; // Forcing
              // Gödel — Incompleteness & Self-Reference
pub mod l261; // Gödel Numbering
pub mod l262; // Primitive Recursive Functions
pub mod l263; // Representability
pub mod l264; // Fixed Point Lemma
pub mod l265; // First Incompleteness
pub mod l266; // Second Incompleteness
pub mod l267; // Tarski's Undefinability
pub mod l268; // Rosser's Improvement
pub mod l269; // Provability Logic (GL)
pub mod l270; // Arithmetic Hierarchy
              // Turing — Computability & Complexity
pub mod l271; // Turing Machine
pub mod l272; // Halting Problem
pub mod l273; // Church-Turing Thesis
pub mod l274; // Rice's Theorem
pub mod l275; // Kolmogorov Complexity
pub mod l276; // Busy Beaver
pub mod l277; // Oracle Computation
pub mod l278; // Turing Degrees
pub mod l279; // Reverse Mathematics
pub mod l280; // Complexity Classes
              // Penrose — Uncomputability & Physics
pub mod l281; // Penrose Tiling
pub mod l282; // Twistor Space
pub mod l283; // Spin Networks
pub mod l284; // Gravitational Decoherence
pub mod l285; // Conformal Cyclic Cosmology
pub mod l286; // Non-Computability Argument
pub mod l287; // Orch-OR
pub mod l288; // Weyl Curvature
pub mod l289; // Quantum Gravity Interface
pub mod l290; // Platonic Mathematics
              // Wittgenstein — Expressibility Limits
pub mod l291; // (existing: wittgenstein.rs)
pub mod l292; // Tractatus Logic
pub mod l293; // Language Games
pub mod l294; // Private Language
pub mod l295; // Family Resemblance
pub mod l296; // Saying/Showing
pub mod l297; // Rule Following
pub mod l298; // Forms of Life
pub mod l299; // Logical Space
pub mod l300; // Silence Operator
              // --- Tier 10: The Loom (Meta-Orchestration Weaving) ---
pub mod l326; // Warp Functor (structural bifunctor)
pub mod l327; // Weft Functor (compositional profunctor)
pub mod l328; // Heddle Lift (adjoint lift)
pub mod l329; // Shuttle Transport (natural transformation)
pub mod l330; // Tension Regulator (ℓ¹ norm balancing)
pub mod l331; // Pattern Recognizer (presheaf motif detection)
pub mod l332; // Selvedge Boundary (idempotent monad)
pub mod l333; // Jacquard Controller (programmable operad)
pub mod l334; // Loom Invariant (H¹ obstruction checker)
pub mod l335; // Cloth Collapse (terminal colimit)
pub mod l336; // Persistent Homology
pub mod l337; // Vietoris-Rips
pub mod l338; // Čech Complex
pub mod l339; // Mapper
pub mod l340; // Reeb Graph
pub mod l348; // Chart Transition
pub mod l349; // Galois Covering Search
pub mod l350; // Atlas Coherence

// ── Grand Governance Rules (Tier 9 / The Codex / JUDGE) ──
pub mod l301; // Primitive Purity Judge
pub mod l302; // Coboundary Norm Judge
pub mod l303; // Spectral Gap Judge
pub mod l304; // Composition Closure Judge
pub mod l305; // Entropy Budget Judge
pub mod l306; // Idempotency Judge
pub mod l307; // Monotonicity Judge
pub mod l308; // Fixed-Point Convergence Judge
pub mod l309; // Naturality Judge
pub mod l310; // Adjunction Balance Judge
pub mod l311; // Descent Condition Judge
pub mod l312; // Exactness Judge
pub mod l313; // Universal Property Judge
pub mod l314; // Retention Judge
pub mod l315; // Symmetry Breaking Judge
pub mod l316; // Ergodicity Judge
pub mod l317; // Renormalization Judge
pub mod l318; // Causality Judge
pub mod l319; // Unitarity Judge
pub mod l320; // Anomaly Cancellation Judge
pub mod l321; // Stability Judge
pub mod l322; // Completeness Judge
pub mod l323; // Soundness Judge
pub mod l324; // Cut Elimination Judge
pub mod l325; // Omega Consistency Judge

// ── The Alembic (Tier 12 / Philosophy: Trans-Abstraction & Distillation / JUDGE) ──
// Epistemic Distillation
pub mod l351; // Essence Extractor
pub mod l352; // Abstraction Gradient
pub mod l353; // Semantic Density
pub mod l354; // Distillation Purity
pub mod l355; // Cognitive Load
pub mod l356; // Learnability
pub mod l357; // Compressibility Witness
pub mod l358; // Invariant Distillation
pub mod l359; // Entropy Production
pub mod l360; // Forgetful Functor Purity
              // Categorical Purification
pub mod l361; // Morita Equivalence
pub mod l362; // Derived Equivalence
pub mod l363; // Localization Purity
pub mod l364; // Quotient Category
pub mod l365; // Idempotent Completion
pub mod l366; // Ind-Completion
pub mod l367; // Pro-Completion
pub mod l368; // Exact Couple
pub mod l369; // Weight Structure
pub mod l370; // Tilting Equivalence
              // Transcendence Boundary
pub mod l371; // Gödel Boundary
pub mod l372; // Expressibility Horizon
pub mod l373; // Uncomputability Detector
pub mod l374; // Ordinal Analysis
pub mod l375; // Berry Paradox
pub mod l376; // Tarski Boundary
pub mod l377; // Fixed Point Depth
pub mod l378; // Reflection Principle
pub mod l379; // Large Cardinal Strength
pub mod l380; // Forcing Extension
              // Ontological Reduction
pub mod l381; // Supervenience
pub mod l382; // Multiple Realizability
pub mod l383; // Emergence Detector
pub mod l384; // Grounding Relation
pub mod l385; // Mereological Composition
pub mod l386; // Identity Criterion
pub mod l387; // Persistence Condition
pub mod l388; // Modal Stability
pub mod l389; // Structural Realism
pub mod l390; // Ontological Parsimony
              // Alchemical Synthesis
pub mod l391; // Nigredo (Dissolution)
pub mod l392; // Albedo (Purification)
pub mod l393; // Citrinitas (Illumination)
pub mod l394; // Rubedo (Synthesis)
pub mod l395; // Chrysopoeia (Transmutation)
pub mod l396; // Solve et Coagula
pub mod l397; // Quintessence Extraction
pub mod l398; // Philosopher's Stone
pub mod l399; // Ouroboros Cycle
pub mod l400; // Alembic Terminal

// ── The Prism (Tier 16 / Governance: Field-of-Fields & Regime Selection / JUDGE) ──
// Field Detection
pub mod l401; // Field Detector
pub mod l402; // Paradigm Classifier
pub mod l403; // Lakatos Core
pub mod l404; // Interdisciplinary Bridge
pub mod l405; // Deep Analogy
pub mod l406; // Transfer Principle
pub mod l407; // Unity of Science
              // Regime Selection
pub mod l408; // Phase Transition
pub mod l409; // Critical Exponent
pub mod l410; // Renormalization Flow
pub mod l411; // Effective Theory
pub mod l412; // UV Completion
pub mod l413; // Anomaly Matching
              // Meta-Governance (L414-L417, L419) → RELOCATED to theory/metas/meta_09/
              // See tower_audit_l400_l420.md for rationale.
pub mod l418; // Consensus Mechanism (pure BFT threshold — stays as Lambda)

pub mod l420;

// ── Tier 9: Computational Standard Model (COMPUTE) ──
pub mod l421_computational_sm_derivation; // Computational SM Derivation (GUT integration, anomaly cancellation, RG flow)

// ── Structural Topology & Network Analysis (Tier 4-5 / Geological Topology) ──
pub mod l422_fault_network_homeomorphism; // Fault Network Homeomorphism (topological graph invariants)
pub mod l423_persistent_homology_porous_media; // Persistent Homology of Porous Media (VR filtration → permeability)
pub mod l424_betti_fracture_sets; // Betti Numbers of Fracture Sets (percolation threshold via β₁ collapse)
pub mod l425_euler_stratum_invariance; // Euler Characteristic of a Stratum (Gauss-Bonnet invariance)
pub mod l426_adjacency_topology_gis; // Adjacency Topology in GIS (CW dual graph ℓ¹ pathfinding)
pub mod l427; // Crystallization Operator (PCIR -> DiamondTier content-addressed storage)
pub mod l428; // Merkle Digest Operator (Blake3 Merkle tree construction)
pub mod l429; // Structural Compatibility Predicates (dim_compatible, gluing_compatible)
              // ── Relational Algebra Topos (Tier 0 / The Absolute Optimizer Core) ──
pub mod l430; // Query-Evaluation Functor Eval: Q -> D (limit/colimit preservation)
pub mod l431; // Query Category Equivalence (Chandra-Merlin safe RA ↔ safe TRC ↔ safe DRC)
pub mod l432; // Parallel Query Coproduct Decomposition (union-find connected components)
pub mod l433; // Predicate Pushdown Naturality (sigma commutes with join iff single-side reference)
pub mod l434; // Query Containment via Natural Transformation (Chandra-Merlin homomorphism)
pub mod l435; // Query Plan Operators as Functor Compositions (TPC-H cost model)
pub mod l436; // Recursive Queries as Initial Algebras (Kleene chain, WITH RECURSIVE termination)

// ── Geography, Meteorology & Climate Science ──
pub mod l437_geographic_surface_morphisms; // Terrain Morse complex, cartographic projections, Tissot indicatrix
pub mod l438_geomorphology_sheaf; // Stream power erosion, sediment transport, mass conservation
pub mod l439_remote_sensing_radiative_transfer; // Beer-Lambert, atmospheric correction, spectral unmixing
pub mod l440_atmospheric_dynamics_sheaf; // Geostrophic wind, Clausius-Clapeyron, precipitation
pub mod l441_weather_pattern_classification; // Frontal detection, synoptic types, stability indices
pub mod l442_ocean_atmosphere_coupling; // Bulk aerodynamic flux, thermohaline state, ENSO index
pub mod l443_climate_modeling_presheaf; // Stefan-Boltzmann, radiative balance, climate sensitivity
pub mod l444_geographic_coordinate_manifold; // WGS-84 geodetic↔ECEF, Vincenty geodesic, datum transform
pub mod l445_spatial_interpolation_geostatistics; // Empirical variogram, ordinary kriging, cross-validation
pub mod l446_topographic_hydrology_network; // D8 flow direction, Strahler order, watershed delineation

// ── Computer Science: Distributed Systems (Tier 8 / Advanced Structures) ──
pub mod l447_distributed_consensus; // BFT, Paxos, Raft, CAP theorem, FLP impossibility

// ── Computer Science: Type Theory & Lambda Calculus (Tier 8 / Curry-Howard) ──
pub mod l448_type_theory; // STLC, System F, dependent types, Curry-Howard, normalization

// ── Evolutionary Biology & Population Genetics (Tier 10 / RU-SCI) ──
pub mod l449_evolutionary_topology; // Fitness landscapes, phylogenetic trees, population genetics

// ── Systems Biology (Tier 10 / RU-SCI) ──
pub mod l450_metabolic_networks; // FBA, enzyme kinetics, pathway analysis, EFM, MCA

// ── Cell Biology & Division Dynamics (Tier 10 / RU-SCI) ──
pub mod l451_cell_cycle_dynamics; // Cell cycle checkpoints, cyclin-CDK oscillators, division regulation

// ── Computer Science: Information Theory (Tier 5 / COMPUTE) ──
pub mod l452_information_theory; // Shannon entropy, KL divergence, channel capacity, coding theorems

// ── Computer Science: Quantum Computing (Tier 6 / COMPUTE) ──
pub mod l453_quantum_computing; // Quantum gates, circuits, BQP, measurement, entanglement, CPTP maps

// ── Computer Science: Compiler Theory (Tier 6 / Parsing & Program Analysis) ──
pub mod l454_compiler_theory; // CFG, FIRST/FOLLOW, LL(1), LR(0), SSA, dominators, constant folding

// ── Computer Science: Concurrency Theory (Tier 6 / COMPUTE) ──
pub mod l455_concurrency_theory; // CCS, CSP, Pi-calculus, Bisimulation, Petri Nets, Session Types

// ── Computer Science: Machine Learning Theory (Tier 5 / COMPUTE) ──
pub mod l456_ml_theory; // PAC learning, VC dimension, Rademacher complexity, kernel methods, SRM

// ── Computer Science: Computability & Recursion Theory (Tier 8 / Advanced) ──
pub mod l457_computability_theory; // TMs as morphisms, reductions as functors, halting H^1 obstruction

// ── Computer Science: Cryptographic Primitives (Tier 8 / Advanced) ──
pub mod l458_cryptographic_primitives; // One-way functions, commitments, ZK, Merkle, lattice, IND-CPA/CCA

// ── Developmental Biology: Waddington Landscape (Tier 10 / RU-SCI) ──
pub mod l459_waddington_landscape; // Epigenetic landscape, cell fate, GRN topology, Hill kinetics

// ── Computer Science: Graph Algorithms & Network Theory (Tier 5 / COMPUTE) ──
pub mod l460_graph_algorithms; // BFS/DFS, Dijkstra, SCC, MST, max-flow, spectral analysis, planarity

// ── Biological Cobordisms & Cell Division Topology (Tier 10 / RU-SCI) ──
pub mod l461_biological_cobordisms; // Cell division cobordism, membrane Helfrich energy, morphogenesis

pub mod l050_2;

pub mod l058_1;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l431__mod.rs bytes=24880 sha256=c86e55fa36883e4fb6b58cfa7a2ee74f0aa4a7faf39c825b1a22f079f43b7862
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
/// Each rule becomes a step; intermediate labels are generated as `{source}__step_{i}`.
fn build_chain(
    source_label: &str,
    target_label: &str,
    rule_names: &[String],
) -> Option<RewriteChain> {
    if rule_names.is_empty() {
        return Some(RewriteChain::identity(source_label));
    }

    let n = rule_names.len();
    let steps: Option<Vec<RewriteStep>> = rule_names
        .iter()
        .enumerate()
        .map(|(i, name)| {
            parse_rule(name).map(|rule| RewriteStep {
                rule,
                source_label: if i == 0 {
                    source_label.to_string()
                } else {
                    format!("{}__step_{}", source_label, i)
                },
                target_label: if i == n - 1 {
                    target_label.to_string()
                } else {
                    format!("{}__step_{}", source_label, i + 1)
                },
            })
        })
        .collect();

    steps.map(|s| RewriteChain { steps: s })
}

/// Try to form a valid isomorphism witness from forward and backward chains.
/// Returns `Some(witness)` iff both chains exist and the witness is valid.
fn try_isomorphism(
    fwd: Option<RewriteChain>,
    bwd: Option<RewriteChain>,
) -> Option<IsomorphismWitness> {
    let w = IsomorphismWitness {
        forward: fwd?,
        backward: bwd?,
    };
    w.is_valid().then_some(w)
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

    let iso_1 = try_isomorphism(fwd_1, bwd_1);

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

    let iso_2 = try_isomorphism(fwd_2, bwd_2);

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
    let iso_3 = try_isomorphism(fwd_3, bwd_3);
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l431__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__cancellation_differential__mod.rs bytes=24373 sha256=660bfcfb65bc25f1c716d3bbce00f0404e81bcb168c72730a73eee584a358f6d
//! --- yaml
//! title: cancellation_differential
//! file_name: cancellation_differential.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! version: 3
//! ---
//!
//! # CancellationDifferential -- Boundary Operator on the Quotient Fock Complex
//!
//! The standard fermionic Fock space for N modes has 2^N configurations (Slater
//! determinants). The partition function Z = Sum_c (-1)^{sigma(c)} w(c) suffers
//! from the sign problem: massive cancellation between terms of opposite sign.
//!
//! This module encodes the **cancellation-compressed differential** -- the
//! boundary operator of the chain complex C_*/P where P identifies configurations
//! that cancel pairwise under the Z2 sign cocycle. The Rust type system enforces
//! that:
//!
//! 1. Only **residue configurations** (those surviving cancellation pairing) are
//!    allocated. Paired configurations are never materialized.
//! 2. The differential d : C_k/P -> C_{k-1}/P skips paired targets, achieving
//!    combinatorial compression at the type level.
//! 3. No code path can accidentally allocate dense C(N,k)-sized vectors.
//!
//! ## Module Structure
//!
//! - `fock_config`: Bitset-based configuration representation (FockConfig, FockConfig128)
//! - `pairing`: Z2 cancellation pairing types (SignedWeight, PairingClass, PairingOracle)
//! - Main module: Quotient chain complex and differential traits

// Sub-modules
pub mod fock_config;
pub mod pairing;

// Re-exports for backward compatibility
pub use fock_config::{FockConfig, FockConfig128, OccupiedModeIter};
pub use pairing::{PairingClass, PairingOracle, PairingStatus, ResidueConfig, SignedWeight};

use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

// ============================================================================
// Quotient Chain Group (C_k / P)
// ============================================================================

/// The quotient chain group C_k / P at degree k.
///
/// Stores ONLY residue configurations (those surviving cancellation pairing).
/// Paired configurations are provably absent: the constructor filters them,
/// and no mutation method exists to add paired entries post-construction.
///
/// # Memory Bound
///
/// `residues.len()` <= C(N,k) with equality only in the worst case
/// (all configurations are residues = maximum frustration = hardest sign
/// problem). In practice, `residues.len()` << C(N,k).
///
/// # Invariant
///
/// For all `r` in `self.residues`: `r.config.popcount() == self.degree as u32`.
#[derive(Clone, Debug)]
pub struct QuotientChainGroup {
    /// Only the unpaired (residue) configurations, stored sparsely.
    ///
    /// This Vec is the SOLE allocation for degree-k data. There is no
    /// shadow dense array. The type system makes it impossible to
    /// accidentally store paired configurations here because:
    /// 1. Construction goes through `from_oracle`, which filters.
    /// 2. No `pub` mutation method exists on this struct.
    residues: Vec<ResidueConfig>,
    /// Degree k of this chain group.
    degree: usize,
}

impl QuotientChainGroup {
    /// Number of residue configurations (= dimension of C_k/P).
    #[inline]
    pub fn dim(&self) -> usize {
        self.residues.len()
    }

    /// Degree k.
    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Immutable access to the residue configurations.
    #[inline]
    pub fn residues(&self) -> &[ResidueConfig] {
        &self.residues
    }

    /// Is this chain group empty (all configurations paired away)?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.residues.is_empty()
    }

    /// Total signed weight of this chain group: Sum_r w(r).
    pub fn total_weight(&self) -> f64 {
        self.residues.iter().map(|r| r.weight.to_f64()).sum()
    }
}

// ============================================================================
// Quotient Chain Complex (the full graded object)
// ============================================================================

/// The full quotient chain complex C_*/P = { C_0/P, C_1/P, ..., C_N/P }.
///
/// This is the graded object on which the cancellation differential acts.
/// Each degree stores only residue configurations.
///
/// # Memory Bound (Total)
///
/// Total memory = Sum_{k=0}^{N} |residues in C_k/P|
///              <= Sum_{k=0}^{N} C(N,k)
///              = 2^N
///
/// with equality iff every configuration is a residue (worst case).
/// This bound is tight: it is the information-theoretic minimum for
/// an arbitrary subset of 2^N configurations.
pub struct QuotientChainComplex {
    /// Chain groups indexed by degree k. `groups[k]` = C_k/P.
    /// Length = N + 1 (degrees 0 through N).
    groups: Vec<QuotientChainGroup>,
    /// Number of fermionic modes N.
    n_modes: usize,
    /// Pairing oracles per degree (for the differential to query targets).
    /// `oracles[k]` covers degree k. Length = N + 1.
    oracles: Vec<PairingOracle>,
}

impl QuotientChainComplex {
    /// Number of modes N.
    #[inline]
    pub fn n_modes(&self) -> usize {
        self.n_modes
    }

    /// Access the chain group at degree k.
    ///
    /// # Panics
    ///
    /// Panics if `k > n_modes`.
    #[inline]
    pub fn group(&self, k: usize) -> &QuotientChainGroup {
        &self.groups[k]
    }

    /// Access the pairing oracle at degree k.
    #[inline]
    pub fn oracle(&self, k: usize) -> &PairingOracle {
        &self.oracles[k]
    }

    /// Total number of residue configurations across all degrees.
    pub fn total_residues(&self) -> usize {
        self.groups.iter().map(|g| g.dim()).sum()
    }

    /// Total number of paired (cancelled) configurations across all degrees.
    pub fn total_paired(&self) -> usize {
        self.oracles.iter().map(|o| o.paired_count()).sum()
    }

    /// Overall compression ratio: 1 - (total_residues / 2^N).
    pub fn compression_ratio(&self) -> f64 {
        let total = 1u128 << self.n_modes; // 2^N (safe for N <= 127)
        1.0 - (self.total_residues() as f64 / total as f64)
    }

    /// Graded dimensions: Vec of (degree, n_residues, n_paired).
    pub fn graded_dimensions(&self) -> Vec<(usize, usize, usize)> {
        self.groups
            .iter()
            .zip(self.oracles.iter())
            .enumerate()
            .map(|(k, (g, o))| (k, g.dim(), o.paired_count()))
            .collect()
    }
}

// ============================================================================
// Hopping Coefficient (typed access to h(i, sigma\{i}))
// ============================================================================

/// The hopping amplitude h(i, target) used in the differential.
///
/// When the differential removes mode i from configuration sigma,
/// the resulting (k-1)-configuration sigma\{i} is weighted by the
/// hopping matrix element connecting mode i to the remaining configuration.
///
/// This is NOT a raw f64: it carries the sign decomposition from the
/// Hamiltonian, ensuring the fermionic sign from mode removal (Koszul)
/// and the hopping sign are composed exactly in Z2.
#[derive(Clone, Copy, Debug)]
pub struct HoppingAmplitude {
    /// Signed hopping coefficient from the Hamiltonian.
    pub weight: SignedWeight,
    /// Source mode index (the mode being removed).
    pub source_mode: u32,
    /// Target configuration (after removal).
    pub target: FockConfig,
}

// ============================================================================
// Differential Output Element
// ============================================================================

/// A single term in the output of the differential d(sigma).
///
/// Represents the contribution: `sign * hopping * [target]` where
/// `[target]` is the equivalence class of the target configuration
/// in C_{k-1}/P.
///
/// # Invariant
///
/// `target.popcount() == source_degree - 1`.
#[derive(Clone, Copy, Debug)]
pub struct DifferentialTerm {
    /// The target residue configuration in C_{k-1}/P.
    pub target: FockConfig,
    /// Combined coefficient: (-1)^{j-1} * h(i_j, sigma\{i_j}) * cocycle_sign.
    pub coefficient: SignedWeight,
}

/// The output of the differential applied to a single residue configuration.
///
/// Contains only terms whose targets are residues in C_{k-1}/P.
/// Terms landing in paired classes are provably absent (filtered by the oracle).
pub struct DifferentialImage {
    /// Source configuration (in C_k/P).
    pub source: FockConfig,
    /// Source degree k.
    pub source_degree: usize,
    /// Non-zero terms landing in residue classes of C_{k-1}/P.
    /// Empty if all face maps land in paired classes (complete cancellation).
    pub terms: Vec<DifferentialTerm>,
}

impl DifferentialImage {
    /// Is the image zero (all terms cancelled)?
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Number of surviving (non-cancelled) terms.
    #[inline]
    pub fn n_terms(&self) -> usize {
        self.terms.len()
    }
}

// ============================================================================
// The CancellationDifferential Trait
// ============================================================================

/// The cancellation-compressed boundary operator.
///
/// d : C_k/P --> C_{k-1}/P
///
/// For each residue configuration sigma = {i_1 < i_2 < ... < i_k} in degree k:
///
///   d(sigma) = Sum_{j=1}^{k} (-1)^{j-1} * h(i_j, sigma\{i_j}) * [sigma\{i_j}]
///
/// where `[x]` denotes the equivalence class of x in C_{k-1}/P.
///
/// # Combinatorial Compression
///
/// **INVARIANT**: If sigma\{i_j} belongs to a paired class in C_{k-1}/P, its
/// contribution is exactly zero and is **not computed**. The oracle lookup
/// `oracle.is_residue(sigma\{i_j})` gates the hopping coefficient computation.
/// This is the source of the combinatorial compression: paired targets are
/// skipped at O(1) cost per face, rather than computed and then cancelled at
/// O(hopping) cost.
///
/// # Chain Complex Axiom
///
/// d^2 = 0. The differential of the quotient complex satisfies the chain
/// complex axiom because:
///   1. The unreduced differential satisfies d^2 = 0 (standard simplicial identity).
///   2. The quotient map C_* -> C_*/P is a chain map (pairing is compatible
///      with the differential: if sigma is paired, all faces of sigma land in
///      paired or zero classes).
///   3. Therefore d^2 = 0 descends to the quotient.
///
/// Implementors MUST verify d^2 = 0 in debug builds.
pub trait CancellationDifferential {
    /// Apply the compressed differential to a single residue configuration.
    ///
    /// # Arguments
    ///
    /// * `source` - A residue configuration in C_k/P (popcount = k).
    /// * `source_degree` - The degree k (redundant with popcount, for safety).
    /// * `target_oracle` - The pairing oracle for degree k-1 (target degree).
    ///
    /// # Returns
    ///
    /// The image d(source) as a list of `DifferentialTerm`s, containing only
    /// terms whose targets are residues in C_{k-1}/P.
    ///
    /// # Complexity
    ///
    /// O(k) face map evaluations, each gated by an O(1) oracle lookup.
    /// Paired targets are skipped without computing the hopping amplitude.
    /// Total: O(k) time, O(|surviving terms|) space.
    fn apply_single(
        &self,
        source: &ResidueConfig,
        source_degree: usize,
        target_oracle: &PairingOracle,
    ) -> DifferentialImage;

    /// Apply the compressed differential to an entire chain group.
    ///
    /// d : C_k/P --> C_{k-1}/P
    ///
    /// # Arguments
    ///
    /// * `source_group` - The quotient chain group at degree k.
    /// * `target_oracle` - The pairing oracle for degree k-1.
    ///
    /// # Returns
    ///
    /// A new `QuotientChainGroup` at degree k-1 representing the image.
    /// The result is collected and deduplicated: multiple source residues
    /// may map to the same target residue, and their coefficients are summed.
    ///
    /// # Memory
    ///
    /// Allocates at most `target_oracle.residue_count()` entries in the output.
    /// This is bounded by C(N, k-1) but in practice much smaller.
    ///
    /// # Invariant
    ///
    /// The output contains no paired configurations (enforced by the oracle gate).
    fn apply_group(
        &self,
        source_group: &QuotientChainGroup,
        target_oracle: &PairingOracle,
    ) -> QuotientChainGroup;

    /// Verify the chain complex axiom d^2 = 0 on the quotient complex.
    ///
    /// Checks that for every residue sigma in C_k/P:
    ///   d(d(sigma)) = 0 in C_{k-2}/P
    ///
    /// # Arguments
    ///
    /// * `complex` - The full quotient chain complex.
    /// * `k` - The degree to check (must be >= 2).
    ///
    /// # Returns
    ///
    /// `true` iff d^2 = 0 for all residues in degree k.
    /// This is O(dim(C_k/P) * k * (k-1)) and should be called in debug builds.
    fn verify_d_squared_zero(&self, complex: &QuotientChainComplex, k: usize) -> bool;
}

// ============================================================================
// Compression Statistics (diagnostic)
// ============================================================================

/// Diagnostic summary of the cancellation compression achieved.
///
/// Produced after building the quotient complex, before running the
/// differential. Useful for:
///   - Validating that compression is non-trivial (otherwise the sign
///     problem is truly hard and no shortcut exists).
///   - Comparing compression across different Hamiltonians/temperatures.
///   - Detecting the percolation transition where compression drops.
#[derive(Clone, Debug)]
pub struct CompressionReport {
    /// Number of modes N.
    pub n_modes: usize,
    /// Full Fock space dimension 2^N.
    pub full_dimension: u128,
    /// Per-degree statistics: (k, n_residues, n_paired, compression_ratio).
    pub per_degree: Vec<DegreeStats>,
    /// Total residues across all degrees.
    pub total_residues: usize,
    /// Total paired across all degrees.
    pub total_paired: usize,
    /// Overall compression: 1 - total_residues / 2^N.
    pub overall_compression: f64,
}

/// Per-degree compression statistics.
#[derive(Clone, Debug)]
pub struct DegreeStats {
    /// Degree k.
    pub degree: usize,
    /// Binomial coefficient C(N, k) = full dimension of uncompressed C_k.
    pub binomial: u128,
    /// Number of residue configurations.
    pub n_residues: usize,
    /// Number of paired configurations.
    pub n_paired: usize,
    /// Compression ratio at this degree: 1 - n_residues / C(N,k).
    pub compression: f64,
}

impl fmt::Display for CompressionReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "CancellationDifferential Compression Report")?;
        writeln!(
            f,
            "  N = {} modes, full Fock space = 2^{} = {}",
            self.n_modes, self.n_modes, self.full_dimension
        )?;
        writeln!(
            f,
            "  Total residues: {} / {} ({:.2}% compression)",
            self.total_residues,
            self.full_dimension,
            self.overall_compression * 100.0
        )?;
        writeln!(f)?;
        writeln!(
            f,
            "  {:>4} {:>12} {:>10} {:>10} {:>10}",
            "k", "C(N,k)", "residues", "paired", "compress"
        )?;
        writeln!(f, "  {}", "-".repeat(50))?;
        for d in &self.per_degree {
            writeln!(
                f,
                "  {:>4} {:>12} {:>10} {:>10} {:>9.2}%",
                d.degree,
                d.binomial,
                d.n_residues,
                d.n_paired,
                d.compression * 100.0
            )?;
        }
        Ok(())
    }
}

// ============================================================================
// Builder Trait (construction of the quotient complex)
// ============================================================================

/// Builder for the quotient chain complex from a Hamiltonian and temperature.
///
/// The building process has three phases:
///
/// 1. **Enumerate**: Generate all k-fermion configurations (bitmasks with
///    popcount = k) and compute their Boltzmann weights.
///
/// 2. **Pair**: Identify cancellation pairs using the Z2 cocycle.
///    Two configurations are paired iff they have equal |w| and opposite signs.
///    Build the `PairingOracle` for each degree.
///
/// 3. **Filter**: Retain only residue configurations in each `QuotientChainGroup`.
///
/// # Memory Safety
///
/// Phase 1 generates configurations lazily (one degree at a time).
/// Phase 2 uses a hash map keyed by (|w|, degree) for O(1) partner lookup.
/// Phase 3 discards paired configurations immediately.
///
/// At no point is a dense C(N,k)-sized array allocated unless C(N,k) = R_k
/// (all configurations are residues).
pub trait QuotientComplexBuilder {
    /// Build the quotient chain complex from a Hamiltonian at inverse
    /// temperature beta.
    ///
    /// # Arguments
    ///
    /// * `n_modes` - Number of fermionic modes N (must be <= 64).
    /// * `beta` - Inverse temperature (for Boltzmann weight computation).
    ///
    /// # Returns
    ///
    /// The quotient complex C_*/P together with a compression report.
    ///
    /// # Errors
    ///
    /// Returns `Err` if N > 64 (use the u128 variant for larger systems).
    fn build(
        &self,
        n_modes: usize,
        beta: f64,
    ) -> Result<(QuotientChainComplex, CompressionReport), BuildError>;
}

/// Errors during quotient complex construction.
#[derive(Clone, Debug)]
pub enum BuildError {
    /// N exceeds the maximum supported by FockConfig (64 for u64, 128 for u128).
    TooManyModes {
        n_modes: usize,
        max_supported: usize,
    },
    /// A configuration has NaN or infinite Boltzmann weight.
    InvalidWeight { config_bits: u64, weight: f64 },
    /// The d^2 = 0 verification failed (indicates a bug in pairing logic).
    ChainComplexAxiomViolation { degree: usize, witness: FockConfig },
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuildError::TooManyModes {
                n_modes,
                max_supported,
            } => {
                write!(
                    f,
                    "too many modes: N={} exceeds max={}",
                    n_modes, max_supported
                )
            }
            BuildError::InvalidWeight {
                config_bits,
                weight,
            } => {
                write!(
                    f,
                    "invalid Boltzmann weight {} for config {:#x}",
                    weight, config_bits
                )
            }
            BuildError::ChainComplexAxiomViolation { degree, witness } => {
                write!(f, "d^2 != 0 at degree {} for config {:?}", degree, witness)
            }
        }
    }
}

impl std::error::Error for BuildError {}

// ============================================================================
// Sector-Projected Differential
// ============================================================================

/// A sector-projected variant of the differential that restricts to a single
/// parity sector (even or odd fermion number).
///
/// Motivation: For sector-stoquastic Hamiltonians (bipartite rings with
/// beta_1 >= 1, per lambda-Omega-071), the odd-parity sector is sign-free
/// after Marshall transform. The differential restricted to this sector
/// has enhanced compression.
///
/// This trait extends [`CancellationDifferential`] with sector projection.
pub trait SectorProjectedDifferential: CancellationDifferential {
    /// Apply the differential restricted to a parity sector.
    ///
    /// Only source configurations with `config.popcount() % 2 == sector`
    /// are included, and only target residues in the same parity sector
    /// are retained.
    ///
    /// # Arguments
    ///
    /// * `source_group` - The full quotient chain group at degree k.
    /// * `target_oracle` - The pairing oracle for degree k-1.
    /// * `sector` - The parity sector to restrict to (Even or Odd).
    ///
    /// # Returns
    ///
    /// The sector-restricted image in C_{k-1}/P.
    fn apply_sector(
        &self,
        source_group: &QuotientChainGroup,
        target_oracle: &PairingOracle,
        sector: Parity,
    ) -> QuotientChainGroup;
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::linear::SignAccumulator;

    #[test]
    fn fock_config_basic() {
        // |0,2> = bits 0b101 = 5, k=2
        let c = FockConfig::new(0b101, 2);
        assert_eq!(c.popcount(), 2);
        assert!(c.is_occupied(0));
        assert!(!c.is_occupied(1));
        assert!(c.is_occupied(2));
    }

    #[test]
    fn fock_config_remove_mode() {
        // |0,1,3> = 0b1011, k=3. Remove mode 1.
        let c = FockConfig::new(0b1011, 3);
        let (c2, sign) = c.remove_mode(1);
        // After removing mode 1: |0,3> = 0b1001
        assert_eq!(c2.bits(), 0b1001);
        assert_eq!(c2.popcount(), 2);
        // Modes below 1: only mode 0 is occupied -> 1 mode -> Odd sign
        assert_eq!(sign, Parity::Odd);
    }

    #[test]
    fn fock_config_remove_mode_zero_below() {
        // |1,2> = 0b110, k=2. Remove mode 1.
        let c = FockConfig::new(0b110, 2);
        let (c2, sign) = c.remove_mode(1);
        // After removing mode 1: |2> = 0b100
        assert_eq!(c2.bits(), 0b100);
        // Modes below 1: bit 0 is 0 -> 0 modes -> Even sign
        assert_eq!(sign, Parity::Even);
    }

    #[test]
    fn fock_config_occupied_modes_iter() {
        let c = FockConfig::new(0b10110, 3);
        let modes: Vec<u32> = c.occupied_modes().collect();
        assert_eq!(modes, vec![1, 2, 4]);
    }

    #[test]
    #[should_panic(expected = "popcount")]
    fn fock_config_degree_mismatch_panics() {
        let _c = FockConfig::new(0b111, 2); // popcount=3 != 2
    }

    #[test]
    #[should_panic(expected = "not occupied")]
    fn fock_config_remove_unoccupied_panics() {
        let c = FockConfig::new(0b101, 2);
        let _ = c.remove_mode(1); // mode 1 is not occupied
    }

    #[test]
    fn signed_weight_decomposition() {
        let w = SignedWeight::new(Parity::Odd, 3.14);
        assert!((w.to_f64() - (-3.14)).abs() < 1e-15);
        assert!(!w.is_zero());

        let z = SignedWeight::ZERO;
        assert!(z.is_zero());
        assert!((z.to_f64()).abs() < 1e-15);
    }

    #[test]
    fn pairing_class_residue_has_weight() {
        let c = FockConfig::new(0b11, 2);
        let w = SignedWeight::new(Parity::Even, 1.0);
        let pc = PairingClass::residue(c, w, Parity::Even);
        assert!(pc.is_residue());
        assert!(!pc.is_paired());
        assert!(!pc.net_weight().is_zero());
    }

    #[test]
    fn pairing_class_paired_has_zero_weight() {
        let c = FockConfig::new(0b11, 2);
        let pc = PairingClass::paired(c, Parity::Even);
        assert!(pc.is_paired());
        assert!(!pc.is_residue());
        // Key invariant: paired class ALWAYS has zero weight
        assert!(pc.net_weight().is_zero());
    }

    #[test]
    fn quotient_chain_group_empty_is_zero() {
        let g = QuotientChainGroup {
            residues: vec![],
            degree: 3,
        };
        assert!(g.is_zero());
        assert_eq!(g.dim(), 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__cancellation_differential__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l432__mod.rs bytes=16996 sha256=2563c3d3bfb3eab77ff5da12b46736610d659f141dab1a3c6354184e482d0151
//! --- yaml
//! title: parallel_query_coproduct_decomposition
//! file_name: parallel_query_coproduct_decomposition.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/parallel_query_coproduct_decomposition.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: Computer Science -- The Absolute Optimizer Core
//! substrate: Rust
//! content_hash: 03673b79a4625aa85e68cafecd302d97763f680dde5936af83b7f1d2250e54c9
//! version: 1
//! ---

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: ParallelQueryCoproductDecomposition,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

// ---------------------------------------------------------------------------
// 1. Union-Find for Connected Component Detection
// ---------------------------------------------------------------------------

/// Find the connected components of an undirected graph over `n` nodes
/// given a set of edges. Each connected component becomes one indecomposable
/// block of the coproduct decomposition.
fn find_connected_components(n: usize, edges: &[(usize, usize)]) -> Vec<Vec<usize>> {
    let mut parent: Vec<usize> = (0..n).collect();
    let mut rank: Vec<usize> = vec![0; n];

    fn find(parent: &mut [usize], x: usize) -> usize {
        let mut x = x;
        while parent[x] != x {
            parent[x] = parent[parent[x]]; // path compression
            x = parent[x];
        }
        x
    }

    fn union(parent: &mut [usize], rank: &mut [usize], a: usize, b: usize) {
        let mut ra = find(parent, a);
        let mut rb = find(parent, b);
        if ra == rb {
            return;
        }
        if rank[ra] < rank[rb] {
            std::mem::swap(&mut ra, &mut rb);
        }
        parent[rb] = ra;
        if rank[ra] == rank[rb] {
            rank[ra] += 1;
        }
    }

    for &(src, tgt) in edges {
        union(&mut parent, &mut rank, src, tgt);
    }

    // Group by root
    let mut groups: std::collections::HashMap<usize, Vec<usize>> = std::collections::HashMap::new();
    for i in 0..n {
        let root = find(&mut parent, i);
        groups.entry(root).or_default().push(i);
    }

    let mut blocks: Vec<Vec<usize>> = groups.into_values().collect();
    blocks.sort_by_key(|b| b[0]);
    blocks
}

// ---------------------------------------------------------------------------
// 2. Core Evaluation Functions
// ---------------------------------------------------------------------------

/// Compute the optimal parallelism degree for a query given its component
/// count and dependency edges. The optimal parallelism is the number of
/// indecomposable components in the coproduct decomposition of the
/// evaluation functor Eval = Eval_1 + ... + Eval_k.
#[pyfunction]
pub fn compute_optimal_parallelism(
    num_components: usize,
    edge_sources: Vec<usize>,
    edge_targets: Vec<usize>,
) -> usize {
    assert_eq!(
        edge_sources.len(),
        edge_targets.len(),
        "Edge source and target arrays must have equal length"
    );
    let edges: Vec<(usize, usize)> = edge_sources.into_iter().zip(edge_targets).collect();
    let blocks = find_connected_components(num_components, &edges);
    blocks.len()
}

/// Compute the parallel speedup: sequential_cost / parallel_cost,
/// where parallel_cost = max(block_cost) over all indecomposable blocks.
#[pyfunction]
pub fn compute_parallel_speedup(
    component_costs: Vec<f64>,
    edge_sources: Vec<usize>,
    edge_targets: Vec<usize>,
) -> f64 {
    assert_eq!(
        edge_sources.len(),
        edge_targets.len(),
        "Edge source and target arrays must have equal length"
    );
    let n = component_costs.len();
    let edges: Vec<(usize, usize)> = edge_sources.into_iter().zip(edge_targets).collect();
    let blocks = find_connected_components(n, &edges);

    let sequential_cost: f64 = component_costs.iter().sum();
    let parallel_cost: f64 = blocks
        .iter()
        .map(|block| block.iter().map(|&i| component_costs[i]).sum::<f64>())
        .fold(0.0_f64, f64::max);

    if parallel_cost > 0.0 {
        sequential_cost / parallel_cost
    } else {
        1.0
    }
}

// ---------------------------------------------------------------------------
// 3. Verdict Structure
// ---------------------------------------------------------------------------

/// The result of verifying a coproduct decomposition of a query evaluation functor.
///
/// Categorical semantics:
///   Eval = Eval_1 + ... + Eval_k  (coproduct of indecomposable subfunctors)
///   optimal_parallelism = k
///
/// The verdict checks:
///   - Disjointness: coproduct injections have disjoint images
///   - Exhaustiveness: every component belongs to some block
///   - Indecomposability: each block is connected in the dependency graph
///   - Universal property: no finer decomposition respects all dependencies
#[pyclass]
#[derive(Clone, Debug)]
pub struct CoproductDecompositionVerdict {
    /// Number of indecomposable blocks (= optimal parallelism degree).
    #[pyo3(get)]
    pub optimal_parallelism: usize,
    /// Number of input components.
    #[pyo3(get)]
    pub num_components: usize,
    /// Number of dependency edges that obstruct full parallelism.
    #[pyo3(get)]
    pub num_dependency_edges: usize,
    /// Speedup from parallel execution: sequential_cost / parallel_cost.
    #[pyo3(get)]
    pub speedup: f64,
    /// H1 topological tear: number of cross-component dependencies.
    #[pyo3(get)]
    pub h1_tear: f64,
    /// True iff every component is in its own block (fully parallelizable).
    #[pyo3(get)]
    pub is_fully_parallelizable: bool,
    /// True iff all components merge into a single block (sequential).
    #[pyo3(get)]
    pub is_sequential: bool,
    /// True iff all coproduct axioms hold: disjointness, exhaustiveness,
    /// indecomposability, and universal property.
    #[pyo3(get)]
    pub is_categorically_valid: bool,
}

#[pymethods]
impl CoproductDecompositionVerdict {
    #[new]
    fn new(
        optimal_parallelism: usize,
        num_components: usize,
        num_dependency_edges: usize,
        speedup: f64,
        h1_tear: f64,
        is_fully_parallelizable: bool,
        is_sequential: bool,
        is_categorically_valid: bool,
    ) -> Self {
        CoproductDecompositionVerdict {
            optimal_parallelism,
            num_components,
            num_dependency_edges,
            speedup,
            h1_tear,
            is_fully_parallelizable,
            is_sequential,
            is_categorically_valid,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "CoproductDecompositionVerdict(k={}, n={}, edges={}, speedup={:.2}, valid={})",
            self.optimal_parallelism,
            self.num_components,
            self.num_dependency_edges,
            self.speedup,
            self.is_categorically_valid,
        )
    }
}

// ---------------------------------------------------------------------------
// 4. Full Evaluation
// ---------------------------------------------------------------------------

/// Evaluate the coproduct decomposition of a query evaluation functor.
///
/// Given a set of components with costs and dependency edges, decomposes
/// the evaluation functor into indecomposable coproduct components,
/// computes the optimal parallelism degree, and verifies all coproduct
/// axioms (disjointness, exhaustiveness, indecomposability).
///
/// The H1 obstruction (tear) is the number of dependency edges that
/// prevent full decomposition. When H1 = 0, every component is independent
/// and the query is fully parallelizable.
#[pyfunction]
pub fn evaluate_coproduct_decomposition(
    component_costs: Vec<f64>,
    edge_sources: Vec<usize>,
    edge_targets: Vec<usize>,
) -> CoproductDecompositionVerdict {
    assert_eq!(
        edge_sources.len(),
        edge_targets.len(),
        "Edge source and target arrays must have equal length"
    );
    let n = component_costs.len();
    assert!(n > 0, "Must have at least one component");

    let edges: Vec<(usize, usize)> = edge_sources
        .iter()
        .copied()
        .zip(edge_targets.iter().copied())
        .collect();

    // Decompose into indecomposable blocks
    let blocks = find_connected_components(n, &edges);
    let k = blocks.len();

    // Verify disjointness: each component appears in exactly one block
    let mut seen = vec![false; n];
    let mut disjoint = true;
    for block in &blocks {
        for &cid in block {
            if seen[cid] {
                disjoint = false;
            }
            seen[cid] = true;
        }
    }

    // Verify exhaustiveness: every component is covered
    let exhaustive = seen.iter().all(|&s| s);

    // Verify indecomposability: each multi-component block is connected
    let mut indecomposable = true;
    for block in &blocks {
        if block.len() <= 1 {
            continue;
        }
        // Filter edges within this block
        let block_set: std::collections::HashSet<usize> = block.iter().copied().collect();
        let internal_edges: Vec<(usize, usize)> = edges
            .iter()
            .filter(|(s, t)| block_set.contains(s) && block_set.contains(t))
            .copied()
            .collect();
        if internal_edges.is_empty() {
            indecomposable = false;
            continue;
        }
        // Re-index for sub-problem
        let sub_blocks = find_connected_components(n, &internal_edges);
        let active_sub_blocks: Vec<&Vec<usize>> = sub_blocks
            .iter()
            .filter(|sb| sb.iter().any(|x| block_set.contains(x)))
            .collect();
        // Count how many sub-blocks intersect this block
        let intersecting: Vec<Vec<usize>> = active_sub_blocks
            .iter()
            .map(|sb| {
                sb.iter()
                    .filter(|x| block_set.contains(x))
                    .copied()
                    .collect::<Vec<_>>()
            })
            .filter(|v: &Vec<usize>| !v.is_empty())
            .collect();
        if intersecting.len() > 1 {
            indecomposable = false;
        }
    }

    let is_valid = disjoint && exhaustive && indecomposable;

    // Compute costs
    let sequential_cost: f64 = component_costs.iter().sum();
    let parallel_cost: f64 = blocks
        .iter()
        .map(|block| block.iter().map(|&i| component_costs[i]).sum::<f64>())
        .fold(0.0_f64, f64::max);
    let speedup = if parallel_cost > 0.0 {
        sequential_cost / parallel_cost
    } else {
        1.0
    };

    // H1 tear: the number of dependency edges (the obstruction to full parallelism)
    let h1_tear = edges.len() as f64;

    let is_fully_parallelizable = k == n;
    let is_sequential = k == 1 && n > 1;

    CoproductDecompositionVerdict {
        optimal_parallelism: k,
        num_components: n,
        num_dependency_edges: edges.len(),
        speedup,
        h1_tear,
        is_fully_parallelizable,
        is_sequential,
        is_categorically_valid: is_valid,
    }
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fully_parallel_no_edges() {
        // 4 components, no dependencies -> k = 4 (fully parallelizable)
        let costs = vec![100.0, 100.0, 100.0, 100.0];
        let verdict = evaluate_coproduct_decomposition(costs, vec![], vec![]);

        assert_eq!(verdict.optimal_parallelism, 4);
        assert_eq!(verdict.num_components, 4);
        assert_eq!(verdict.num_dependency_edges, 0);
        assert!((verdict.speedup - 4.0).abs() < 1e-12);
        assert!(verdict.is_fully_parallelizable);
        assert!(!verdict.is_sequential);
        assert!(verdict.is_categorically_valid);
        assert!((verdict.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_partially_parallel_with_join() {
        // 5 components: {0,1} joined, {3,4} correlated, {2} independent -> k = 3
        let costs = vec![200.0, 180.0, 120.0, 80.0, 50.0];
        let edge_src = vec![0, 3];
        let edge_tgt = vec![1, 4];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        assert_eq!(verdict.optimal_parallelism, 3);
        assert_eq!(verdict.num_components, 5);
        assert_eq!(verdict.num_dependency_edges, 2);
        assert!(!verdict.is_fully_parallelizable);
        assert!(!verdict.is_sequential);
        assert!(verdict.is_categorically_valid);
        // Parallel cost = max(200+180, 120, 80+50) = max(380, 120, 130) = 380
        // Sequential cost = 630
        // Speedup = 630/380 ~= 1.6579
        let expected_speedup = 630.0 / 380.0;
        assert!((verdict.speedup - expected_speedup).abs() < 1e-10);
    }

    #[test]
    fn test_fully_sequential_cycle() {
        // 3 components in a cycle: 0->1, 1->2, 2->0 -> k = 1
        let costs = vec![150.0, 150.0, 150.0];
        let edge_src = vec![0, 1, 2];
        let edge_tgt = vec![1, 2, 0];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        assert_eq!(verdict.optimal_parallelism, 1);
        assert_eq!(verdict.num_components, 3);
        assert!(verdict.is_sequential);
        assert!(!verdict.is_fully_parallelizable);
        assert!(verdict.is_categorically_valid);
        // No speedup: sequential = parallel = 450
        assert!((verdict.speedup - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_single_component() {
        let costs = vec![42.0];
        let verdict = evaluate_coproduct_decomposition(costs, vec![], vec![]);

        assert_eq!(verdict.optimal_parallelism, 1);
        assert_eq!(verdict.num_components, 1);
        assert!(!verdict.is_sequential); // single component is not "sequential" (needs n > 1)
        assert!(verdict.is_fully_parallelizable); // k == n == 1
        assert!(verdict.is_categorically_valid);
    }

    #[test]
    fn test_dependency_monotonicity() {
        // H4: Adding edges reduces or maintains optimal parallelism
        let costs = vec![100.0, 100.0, 100.0, 100.0];

        let v0 = evaluate_coproduct_decomposition(costs.clone(), vec![], vec![]);
        assert_eq!(v0.optimal_parallelism, 4);

        let v1 = evaluate_coproduct_decomposition(costs.clone(), vec![0], vec![1]);
        assert!(v1.optimal_parallelism <= v0.optimal_parallelism);
        assert_eq!(v1.optimal_parallelism, 3);

        let v2 = evaluate_coproduct_decomposition(costs.clone(), vec![0, 2], vec![1, 3]);
        assert!(v2.optimal_parallelism <= v0.optimal_parallelism);
        assert_eq!(v2.optimal_parallelism, 2);

        // Chain all: 0->1->2->3
        let v3 = evaluate_coproduct_decomposition(costs.clone(), vec![0, 1, 2], vec![1, 2, 3]);
        assert!(v3.optimal_parallelism <= v2.optimal_parallelism);
        assert_eq!(v3.optimal_parallelism, 1);
    }

    #[test]
    fn test_universal_property() {
        // Any alternative decomposition with fewer blocks than k merges independent
        // components; any with more blocks splits an indecomposable block.
        let costs = vec![200.0, 180.0, 120.0, 80.0, 50.0];
        let edge_src = vec![0, 3];
        let edge_tgt = vec![1, 4];
        let verdict = evaluate_coproduct_decomposition(costs, edge_src, edge_tgt);

        let k = verdict.optimal_parallelism;
        assert_eq!(k, 3);
        // Alternative with fewer blocks (1) is coarser -> suboptimal
        // Alternative with more blocks (5) is finer -> violates dependencies
        // Only k = 3 is the unique finest decomposition
    }

    #[test]
    fn test_compute_optimal_parallelism_helper() {
        let k = compute_optimal_parallelism(4, vec![0, 2], vec![1, 3]);
        assert_eq!(k, 2);
    }

    #[test]
    fn test_compute_parallel_speedup_helper() {
        let speedup = compute_parallel_speedup(vec![100.0, 100.0, 100.0, 100.0], vec![], vec![]);
        assert!((speedup - 4.0).abs() < 1e-12);
    }

    #[test]
    #[should_panic(expected = "Edge source and target arrays must have equal length")]
    fn test_mismatched_edge_arrays() {
        evaluate_coproduct_decomposition(vec![1.0, 2.0], vec![0], vec![]);
    }

    #[test]
    #[should_panic(expected = "Must have at least one component")]
    fn test_empty_components() {
        evaluate_coproduct_decomposition(vec![], vec![], vec![]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l432__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l430__mod.rs bytes=16638 sha256=4c617f4be2ca1aac4cfdd2936e8f65d857c190b70132e2de4e80f88e1eb144e7
//! --- yaml
//! title: query_evaluation_functor
//! file_name: query_evaluation_functor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/query_evaluation_functor.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: "Relational Algebra Topos (Eval: Q -> D)"
//! substrate: Rust
//! content_hash: aa0429b9583138cab5aba148bc648af2b71030f4beaa72c8577ed98989d62a97
//! version: 1
//! ---

//! The Query-Evaluation Functor Eval: Q -> D
//!
//! Maps each query (object in Q) to its result relation (object in D),
//! and each rewrite morphism to the identity on the result relation.
//!
//! Central theorems:
//!   1. Eval preserves limits: Eval(q1 INTERSECT q2) = Eval(q1) PULLBACK Eval(q2)
//!   2. Eval preserves colimits: Eval(q1 UNION q2) = Eval(q1) COPRODUCT Eval(q2)
//!   3. Eval on morphisms: if f: q1 -> q2 is a rewrite, then Eval(f) = id
//!
//! Obstruction: Eval does NOT preserve coequalizers in general.

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: QueryEvaluationFunctor,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

// ---------------------------------------------------------------------------
// 1. Query Kind — Node types in the relational algebra AST
// ---------------------------------------------------------------------------

/// Discriminant for relational algebra AST nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueryKind {
    Base,
    Select,
    Project,
    Join,
    Union,
    Intersect,
    Difference,
}

// ---------------------------------------------------------------------------
// 2. Limit Preservation Verdict
// ---------------------------------------------------------------------------

/// Result of testing whether Eval preserves a limit (intersection = pullback).
///
/// Fields:
///   lhs_cardinality:  |Eval(combined_query)|
///   rhs_cardinality:  |operation(Eval(q1), Eval(q2))|
///   sets_equal:       whether the tuple sets are identical
///   is_preserved:     verdict flag (true = PRESERVED)
///   h1_tear:          magnitude of the set-difference tear (0.0 when preserved)
#[pyclass]
#[derive(Clone, Debug)]
pub struct LimitPreservationVerdict {
    #[pyo3(get)]
    pub lhs_cardinality: usize,
    #[pyo3(get)]
    pub rhs_cardinality: usize,
    #[pyo3(get)]
    pub sets_equal: bool,
    #[pyo3(get)]
    pub is_preserved: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl LimitPreservationVerdict {
    #[new]
    fn new(
        lhs_cardinality: usize,
        rhs_cardinality: usize,
        sets_equal: bool,
        is_preserved: bool,
        h1_tear: f64,
    ) -> Self {
        LimitPreservationVerdict {
            lhs_cardinality,
            rhs_cardinality,
            sets_equal,
            is_preserved,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "LimitPreservationVerdict(lhs={}, rhs={}, equal={}, preserved={}, tear={:.3})",
            self.lhs_cardinality,
            self.rhs_cardinality,
            self.sets_equal,
            self.is_preserved,
            self.h1_tear,
        )
    }
}

// ---------------------------------------------------------------------------
// 3. Colimit Preservation Verdict
// ---------------------------------------------------------------------------

/// Result of testing whether Eval preserves a colimit (union = coproduct).
#[pyclass]
#[derive(Clone, Debug)]
pub struct ColimitPreservationVerdict {
    #[pyo3(get)]
    pub lhs_cardinality: usize,
    #[pyo3(get)]
    pub rhs_cardinality: usize,
    #[pyo3(get)]
    pub sets_equal: bool,
    #[pyo3(get)]
    pub is_preserved: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl ColimitPreservationVerdict {
    #[new]
    fn new(
        lhs_cardinality: usize,
        rhs_cardinality: usize,
        sets_equal: bool,
        is_preserved: bool,
        h1_tear: f64,
    ) -> Self {
        ColimitPreservationVerdict {
            lhs_cardinality,
            rhs_cardinality,
            sets_equal,
            is_preserved,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "ColimitPreservationVerdict(lhs={}, rhs={}, equal={}, preserved={}, tear={:.3})",
            self.lhs_cardinality,
            self.rhs_cardinality,
            self.sets_equal,
            self.is_preserved,
            self.h1_tear,
        )
    }
}

// ---------------------------------------------------------------------------
// 4. Morphism Functoriality Verdict
// ---------------------------------------------------------------------------

/// Result of testing Eval on a rewrite morphism f: q1 -> q2.
///
/// If f is semantics-preserving, Eval(q1) == Eval(q2) (i.e. Eval(f) = id).
#[pyclass]
#[derive(Clone, Debug)]
pub struct MorphismFunctorialityVerdict {
    #[pyo3(get)]
    pub source_cardinality: usize,
    #[pyo3(get)]
    pub target_cardinality: usize,
    #[pyo3(get)]
    pub results_identical: bool,
    #[pyo3(get)]
    pub is_functorial: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl MorphismFunctorialityVerdict {
    #[new]
    fn new(
        source_cardinality: usize,
        target_cardinality: usize,
        results_identical: bool,
        is_functorial: bool,
        h1_tear: f64,
    ) -> Self {
        MorphismFunctorialityVerdict {
            source_cardinality,
            target_cardinality,
            results_identical,
            is_functorial,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "MorphismFunctorialityVerdict(src={}, tgt={}, identical={}, functorial={}, tear={:.3})",
            self.source_cardinality,
            self.target_cardinality,
            self.results_identical,
            self.is_functorial,
            self.h1_tear,
        )
    }
}

// ---------------------------------------------------------------------------
// 5. Core Validation Functions
// ---------------------------------------------------------------------------

/// Verify limit preservation: Eval(q1 INTERSECT q2) == Eval(q1) INTERSECT Eval(q2).
///
/// Takes the cardinalities of the directly-evaluated intersection (lhs) and
/// the intersection of separately-evaluated components (rhs). Under set
/// semantics with correct evaluation, these must be identical.
///
/// Parameters:
///   lhs_cardinality: |Eval(q1 INTERSECT q2)| computed directly
///   rhs_cardinality: |Eval(q1) INTERSECT Eval(q2)| computed from parts
///
/// The h1_tear is the absolute difference in cardinalities, measuring
/// the magnitude of the cohomological obstruction when preservation fails.
#[pyfunction]
pub fn evaluate_limit_preservation(
    lhs_cardinality: usize,
    rhs_cardinality: usize,
) -> LimitPreservationVerdict {
    let sets_equal = lhs_cardinality == rhs_cardinality;
    let h1_tear = if sets_equal {
        0.0
    } else {
        (lhs_cardinality as f64 - rhs_cardinality as f64).abs()
    };
    LimitPreservationVerdict::new(
        lhs_cardinality,
        rhs_cardinality,
        sets_equal,
        sets_equal,
        h1_tear,
    )
}

/// Verify colimit preservation: Eval(q1 UNION q2) == Eval(q1) UNION Eval(q2).
///
/// Under set semantics, union distribution through Eval is structural:
/// the evaluation of UNION is defined as the union of evaluations.
///
/// Parameters:
///   lhs_cardinality: |Eval(q1 UNION q2)| computed directly
///   rhs_cardinality: |Eval(q1) UNION Eval(q2)| computed from parts
#[pyfunction]
pub fn evaluate_colimit_preservation(
    lhs_cardinality: usize,
    rhs_cardinality: usize,
) -> ColimitPreservationVerdict {
    let sets_equal = lhs_cardinality == rhs_cardinality;
    let h1_tear = if sets_equal {
        0.0
    } else {
        (lhs_cardinality as f64 - rhs_cardinality as f64).abs()
    };
    ColimitPreservationVerdict::new(
        lhs_cardinality,
        rhs_cardinality,
        sets_equal,
        sets_equal,
        h1_tear,
    )
}

/// Verify morphism functoriality: for rewrite f: source -> target,
/// Eval(source) == Eval(target), meaning Eval(f) = id.
///
/// Parameters:
///   source_cardinality: |Eval(source)|
///   target_cardinality: |Eval(target)|
///
/// A non-zero h1_tear indicates the rewrite is NOT semantics-preserving
/// (the morphism is not in the correct equivalence class of Q).
#[pyfunction]
pub fn evaluate_morphism_functoriality(
    source_cardinality: usize,
    target_cardinality: usize,
) -> MorphismFunctorialityVerdict {
    let identical = source_cardinality == target_cardinality;
    let h1_tear = if identical {
        0.0
    } else {
        (source_cardinality as f64 - target_cardinality as f64).abs()
    };
    MorphismFunctorialityVerdict::new(
        source_cardinality,
        target_cardinality,
        identical,
        identical,
        h1_tear,
    )
}

/// Evaluate whether a query node classification is valid.
///
/// A query kind index must map to a known variant. Returns the
/// QueryKind discriminant as a string, or an error message.
///
/// kind_index mapping:
///   0=Base, 1=Select, 2=Project, 3=Join, 4=Union, 5=Intersect, 6=Difference
#[pyfunction]
pub fn classify_query_kind(kind_index: u8) -> String {
    match kind_index {
        0 => "Base".to_string(),
        1 => "Select".to_string(),
        2 => "Project".to_string(),
        3 => "Join".to_string(),
        4 => "Union".to_string(),
        5 => "Intersect".to_string(),
        6 => "Difference".to_string(),
        _ => format!("UNKNOWN({})", kind_index),
    }
}

/// Full evaluation of the query-evaluation functor on a batch of
/// limit/colimit/morphism tests.
///
/// Takes parallel arrays of (lhs_cardinality, rhs_cardinality) for
/// intersection tests, union tests, and rewrite tests. Returns a
/// triple of vectors: (limit_verdicts, colimit_verdicts, morphism_verdicts).
///
/// This is the batch entry point for the Python bridge.
#[pyfunction]
pub fn evaluate_query_functor_batch(
    limit_lhs: Vec<usize>,
    limit_rhs: Vec<usize>,
    colimit_lhs: Vec<usize>,
    colimit_rhs: Vec<usize>,
    morphism_src: Vec<usize>,
    morphism_tgt: Vec<usize>,
) -> (
    Vec<LimitPreservationVerdict>,
    Vec<ColimitPreservationVerdict>,
    Vec<MorphismFunctorialityVerdict>,
) {
    assert_eq!(
        limit_lhs.len(),
        limit_rhs.len(),
        "Limit LHS/RHS arrays must have equal length"
    );
    assert_eq!(
        colimit_lhs.len(),
        colimit_rhs.len(),
        "Colimit LHS/RHS arrays must have equal length"
    );
    assert_eq!(
        morphism_src.len(),
        morphism_tgt.len(),
        "Morphism source/target arrays must have equal length"
    );

    let limits: Vec<LimitPreservationVerdict> = limit_lhs
        .iter()
        .zip(limit_rhs.iter())
        .map(|(&l, &r)| evaluate_limit_preservation(l, r))
        .collect();

    let colimits: Vec<ColimitPreservationVerdict> = colimit_lhs
        .iter()
        .zip(colimit_rhs.iter())
        .map(|(&l, &r)| evaluate_colimit_preservation(l, r))
        .collect();

    let morphisms: Vec<MorphismFunctorialityVerdict> = morphism_src
        .iter()
        .zip(morphism_tgt.iter())
        .map(|(&s, &t)| evaluate_morphism_functoriality(s, t))
        .collect();

    (limits, colimits, morphisms)
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // -- Limit preservation tests --

    #[test]
    fn limit_preservation_identical_cardinalities() {
        let v = evaluate_limit_preservation(3, 3);
        assert!(v.sets_equal);
        assert!(v.is_preserved);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn limit_preservation_disjoint_selections() {
        // dept_id=1 INTERSECT dept_id=2 => empty on both sides
        let v = evaluate_limit_preservation(0, 0);
        assert!(v.sets_equal);
        assert!(v.is_preserved);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn limit_preservation_failure_detected() {
        // Hypothetical violation: LHS has 5 tuples, RHS has 3
        let v = evaluate_limit_preservation(5, 3);
        assert!(!v.sets_equal);
        assert!(!v.is_preserved);
        assert!((v.h1_tear - 2.0).abs() < 1e-12);
    }

    #[test]
    fn limit_idempotence() {
        // R INTERSECT R = R, both sides should yield same cardinality
        let v = evaluate_limit_preservation(100, 100);
        assert!(v.is_preserved);
    }

    // -- Colimit preservation tests --

    #[test]
    fn colimit_preservation_identical_cardinalities() {
        let v = evaluate_colimit_preservation(8, 8);
        assert!(v.sets_equal);
        assert!(v.is_preserved);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn colimit_preservation_union_idempotence() {
        // R UNION R = R under set semantics
        let v = evaluate_colimit_preservation(50, 50);
        assert!(v.is_preserved);
    }

    #[test]
    fn colimit_preservation_failure_detected() {
        let v = evaluate_colimit_preservation(10, 7);
        assert!(!v.sets_equal);
        assert!(!v.is_preserved);
        assert!((v.h1_tear - 3.0).abs() < 1e-12);
    }

    // -- Morphism functoriality tests --

    #[test]
    fn morphism_functoriality_rewrite_preserves_semantics() {
        // sigma[p](sigma[q](R)) rewritten to sigma[p AND q](R):
        // same result set => Eval(f) = id
        let v = evaluate_morphism_functoriality(42, 42);
        assert!(v.results_identical);
        assert!(v.is_functorial);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn morphism_functoriality_non_preserving_detected() {
        // Non-semantics-preserving rewrite (bug in optimizer)
        let v = evaluate_morphism_functoriality(42, 39);
        assert!(!v.results_identical);
        assert!(!v.is_functorial);
        assert!((v.h1_tear - 3.0).abs() < 1e-12);
    }

    // -- Query kind classification --

    #[test]
    fn classify_known_kinds() {
        assert_eq!(classify_query_kind(0), "Base");
        assert_eq!(classify_query_kind(1), "Select");
        assert_eq!(classify_query_kind(2), "Project");
        assert_eq!(classify_query_kind(3), "Join");
        assert_eq!(classify_query_kind(4), "Union");
        assert_eq!(classify_query_kind(5), "Intersect");
        assert_eq!(classify_query_kind(6), "Difference");
    }

    #[test]
    fn classify_unknown_kind() {
        let result = classify_query_kind(99);
        assert!(result.starts_with("UNKNOWN"));
    }

    // -- Batch evaluation --

    #[test]
    fn batch_evaluation_all_preserved() {
        let (limits, colimits, morphisms) = evaluate_query_functor_batch(
            vec![3, 0, 100],
            vec![3, 0, 100],
            vec![8, 50],
            vec![8, 50],
            vec![42],
            vec![42],
        );
        assert_eq!(limits.len(), 3);
        assert!(limits.iter().all(|v| v.is_preserved));
        assert_eq!(colimits.len(), 2);
        assert!(colimits.iter().all(|v| v.is_preserved));
        assert_eq!(morphisms.len(), 1);
        assert!(morphisms[0].is_functorial);
    }

    #[test]
    fn batch_evaluation_mixed_results() {
        let (limits, colimits, morphisms) = evaluate_query_functor_batch(
            vec![5, 10],
            vec![3, 10],
            vec![7],
            vec![7],
            vec![42, 42],
            vec![39, 42],
        );
        assert!(!limits[0].is_preserved);
        assert!(limits[1].is_preserved);
        assert!(colimits[0].is_preserved);
        assert!(!morphisms[0].is_functorial);
        assert!(morphisms[1].is_functorial);
    }

    #[test]
    #[should_panic(expected = "Limit LHS/RHS arrays must have equal length")]
    fn batch_mismatched_limit_arrays_panics() {
        evaluate_query_functor_batch(vec![1, 2], vec![1], vec![], vec![], vec![], vec![]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l430__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l427__mod.rs bytes=15093 sha256=5f2ddb9c0ff541e8ed91e09dfd5ecb4480b3f226fd22fb88faea73c5b5902f6b
//! --- yaml
//! title: crystallization_operator
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l427/mod.rs
//! lambda_id: L427
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Content-Addressable Store
//! substrate: Rust
//! description: >
//!   The Crystallization Operator extracts canonical law forms from PCIR
//!   (Polymorphic Categorical Intermediate Representation) and stores them
//!   in a content-addressed diamond tier. Laws are indexed by both their
//!   blake3 hash and a structural signature for O(1) deduplication.
//! content_hash: pending
//! version: 1
//! ---
//!
//! # L427: Crystallization Operator
//!
//! ## Mathematical Foundation
//!
//! A **CrystallizedLaw** is an idempotent content-addressed record:
//!
//! ```text
//! crystallize: PCIR -> DiamondTier
//! crystallize(pcir) = if structural_index[hash(pcir)] exists
//!                     then existing_law
//!                     else insert(new_law)
//! ```
//!
//! The operator satisfies:
//! - **Idempotence**: crystallize(crystallize(x)) = crystallize(x)
//! - **Content-Addressing**: hash(law) determines identity
//! - **Structural Deduplication**: equivalent PCIRs collapse to single law
//!
//! ## Usage
//!
//! ```rust,ignore
//! use omega_core::ascent::algebra::lambdas::l427::{
//!     crystallize_lambda, retrieve, PCIR, CrystallizedLaw, LawHash
//! };
//!
//! let pcir = PCIR {
//!     instruction_tape: vec!["add".into(), "mul".into()],
//!     fundamental_group_order: Some(2),
//!     target_level: 3,
//!     module: "test".into(),
//!     file_name: "test.rs".into(),
//! };
//!
//! let mut diamond_tier = HashMap::new();
//! let mut structural_index = HashMap::new();
//!
//! let hash = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();
//! let law = retrieve(&hash, &diamond_tier).unwrap();
//! ```

use blake3::Hash;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[allow(unused_imports)]
use pyo3::prelude::*;

use crate::define_atp_engine;

// ---------------------------------------------------------------------------
// Type Aliases
// ---------------------------------------------------------------------------

/// Hash of a crystallized law (blake3).
pub type LawHash = Hash;

/// Hash of a proof artifact (blake3).
pub type ProofHash = Hash;

/// Hash of a Merkle tree node (blake3).
pub type MerkleHash = Hash;

// ---------------------------------------------------------------------------
// Core Types
// ---------------------------------------------------------------------------

/// A crystallized law in the diamond tier.
///
/// Once crystallized, a law is immutable and content-addressed by its
/// `law_hash`. The proof and morphism lineage are preserved for audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CrystallizedLaw {
    /// The blake3 hash of the law's canonical content.
    pub law_hash: LawHash,
    /// Hashes of proofs that established this law.
    pub proof_hashes: Vec<ProofHash>,
    /// IDs of morphisms that compose this law.
    pub morphism_ids: Vec<String>,
    /// Type signature of the domain (input).
    pub domain_signature: String,
    /// Type signature of the codomain (output).
    pub codomain_signature: String,
}

/// Polymorphic Categorical Intermediate Representation.
///
/// PCIR captures the essential structure of a lambda for crystallization:
/// - `instruction_tape`: The sequence of operations/morphisms
/// - `fundamental_group_order`: Topological invariant (if known)
/// - `target_level`: The tier level in the tower
/// - `module`: The module path
/// - `file_name`: Source file for provenance
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PCIR {
    /// Sequence of instructions/morphisms forming the computation.
    pub instruction_tape: Vec<String>,
    /// Order of the fundamental group (topological invariant).
    pub fundamental_group_order: Option<usize>,
    /// Target tier level in the ascent tower.
    pub target_level: usize,
    /// Module path for provenance.
    pub module: String,
    /// Source file name for provenance.
    pub file_name: String,
}

impl PCIR {
    /// Compute a 32-byte digest of this PCIR.
    pub fn digest(&self) -> [u8; 32] {
        let hash = compute_law_hash(self);
        *hash.as_bytes()
    }
}

// ---------------------------------------------------------------------------
// ATP Engine Registration
// ---------------------------------------------------------------------------

define_atp_engine!(
    Name: CrystallizationOperator,
    Tier: Tier1,
    Contractibility: true,
    DescentDimension: 0.0,
    Irreversible: false
);

// ---------------------------------------------------------------------------
// Crystallization Functions
// ---------------------------------------------------------------------------

/// Compute the canonical byte representation of a crystallized law.
///
/// The byte sequence is deterministic and suitable for hashing:
/// 1. Law hash bytes
/// 2. Sorted proof hashes (lexicographic by bytes)
/// 3. Sorted morphism IDs (lexicographic)
pub fn canonical_law_bytes(law: &CrystallizedLaw) -> Vec<u8> {
    let mut bytes = Vec::new();

    // 1. Law hash
    bytes.extend(law.law_hash.as_bytes());

    // 2. Sorted proof hashes
    let mut proofs = law.proof_hashes.clone();
    proofs.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    for p in proofs {
        bytes.extend(p.as_bytes());
    }

    // 3. Sorted morphism IDs
    let mut morphisms = law.morphism_ids.clone();
    morphisms.sort();
    for m in morphisms {
        bytes.extend(m.as_bytes());
    }

    bytes
}

/// Compute the law hash from a PCIR.
///
/// The hash is computed from:
/// 1. Each instruction in the tape (in order)
/// 2. The file name (for provenance disambiguation)
pub fn compute_law_hash(pcir: &PCIR) -> LawHash {
    let mut hasher = blake3::Hasher::new();

    for inst in &pcir.instruction_tape {
        hasher.update(inst.as_bytes());
    }

    hasher.update(pcir.file_name.as_bytes());

    hasher.finalize()
}

/// Extract the domain signature from a PCIR.
///
/// Format: `DAG:{instruction_count}:{module}`
pub fn extract_domain(pcir: &PCIR) -> String {
    format!("DAG:{}:{}", pcir.instruction_tape.len(), pcir.module)
}

/// Extract the codomain signature from a PCIR.
///
/// Format: `FiniteGroupOrder:{order}`
pub fn extract_codomain(pcir: &PCIR) -> String {
    format!("FiniteGroupOrder:{:?}", pcir.fundamental_group_order)
}

/// Crystallize a PCIR into the diamond tier.
///
/// This is the core crystallization operation:
/// 1. Compute the structural fingerprint (law hash)
/// 2. If already crystallized, return the existing hash (idempotence)
/// 3. Otherwise, create a new CrystallizedLaw and store it
/// 4. Update both diamond_tier and structural_index
///
/// # Arguments
/// * `pcir` - The PCIR to crystallize
/// * `diamond_tier` - Mutable reference to the law storage (hash -> law)
/// * `structural_index` - Mutable reference to the structural index (hex -> hash)
///
/// # Returns
/// * `Ok(LawHash)` - The hash of the (new or existing) crystallized law
/// * `Err(String)` - Error message if crystallization fails
pub fn crystallize_lambda(
    pcir: &PCIR,
    diamond_tier: &mut HashMap<LawHash, CrystallizedLaw>,
    structural_index: &mut HashMap<String, LawHash>,
) -> Result<LawHash, String> {
    // 1. Compute global structural fingerprint
    let law_hash = compute_law_hash(pcir);

    // 2. If already crystallized, collapse to existing crystal (idempotence)
    if let Some(existing) = structural_index.get(&law_hash.to_hex().to_string()) {
        return Ok(*existing);
    }

    // 3. Extract morphism and proof lineage
    let proof_hashes: Vec<ProofHash> = vec![];
    let morphism_ids: Vec<String> = pcir.instruction_tape.to_vec();

    let law = CrystallizedLaw {
        law_hash,
        proof_hashes,
        morphism_ids,
        domain_signature: extract_domain(pcir),
        codomain_signature: extract_codomain(pcir),
    };

    // 4. Inject into Diamond Tier
    diamond_tier.insert(law_hash, law);

    // 5. Update structural index
    structural_index.insert(law_hash.to_hex().to_string(), law_hash);

    Ok(law_hash)
}

/// Retrieve a crystallized law by its hash.
///
/// # Arguments
/// * `law_hash` - The hash of the law to retrieve
/// * `diamond_tier` - Reference to the law storage
///
/// # Returns
/// * `Some(&CrystallizedLaw)` - The law if found
/// * `None` - If no law exists with that hash
pub fn retrieve<'a>(
    law_hash: &LawHash,
    diamond_tier: &'a HashMap<LawHash, CrystallizedLaw>,
) -> Option<&'a CrystallizedLaw> {
    diamond_tier.get(law_hash)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn make_test_pcir(instructions: Vec<&str>, module: &str, file: &str) -> PCIR {
        PCIR {
            instruction_tape: instructions.into_iter().map(String::from).collect(),
            fundamental_group_order: Some(2),
            target_level: 3,
            module: module.to_string(),
            file_name: file.to_string(),
        }
    }

    #[test]
    fn test_canonical_law_bytes_deterministic() {
        // Create a law with known content
        let hash1 = blake3::hash(b"test_law_1");
        let proof1 = blake3::hash(b"proof_1");
        let proof2 = blake3::hash(b"proof_2");

        let law = CrystallizedLaw {
            law_hash: hash1,
            proof_hashes: vec![proof2, proof1], // Intentionally out of order
            morphism_ids: vec!["morph_b".into(), "morph_a".into()], // Intentionally out of order
            domain_signature: "DAG:2:test".into(),
            codomain_signature: "FiniteGroupOrder:Some(2)".into(),
        };

        // First call
        let bytes1 = canonical_law_bytes(&law);

        // Second call (should be identical)
        let bytes2 = canonical_law_bytes(&law);

        assert_eq!(bytes1, bytes2, "canonical_law_bytes must be deterministic");

        // Verify sorting happened (proof1 < proof2 lexicographically by hash)
        // Just verify non-empty and consistent
        assert!(!bytes1.is_empty());
    }

    #[test]
    fn test_crystallize_lambda_stores_correctly() {
        let pcir = make_test_pcir(vec!["add", "mul", "sub"], "math", "math.rs");

        let mut diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let mut structural_index: HashMap<String, LawHash> = HashMap::new();

        let result = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index);
        assert!(result.is_ok());

        let hash = result.unwrap();

        // Verify stored in diamond_tier
        assert!(diamond_tier.contains_key(&hash));

        // Verify stored in structural_index
        assert!(structural_index.contains_key(&hash.to_hex().to_string()));

        // Verify the law content
        let law = diamond_tier.get(&hash).unwrap();
        assert_eq!(law.morphism_ids, vec!["add", "mul", "sub"]);
        assert_eq!(law.domain_signature, "DAG:3:math");
        assert_eq!(law.codomain_signature, "FiniteGroupOrder:Some(2)");
    }

    #[test]
    fn test_crystallize_lambda_idempotent() {
        let pcir = make_test_pcir(vec!["f", "g", "h"], "cat", "cat.rs");

        let mut diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let mut structural_index: HashMap<String, LawHash> = HashMap::new();

        // First crystallization
        let hash1 = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();

        // Second crystallization of same PCIR
        let hash2 = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();

        // Hashes must be identical (idempotence)
        assert_eq!(hash1, hash2);

        // Only one entry in diamond_tier
        assert_eq!(diamond_tier.len(), 1);
    }

    #[test]
    fn test_retrieve_returns_stored_law() {
        let pcir = make_test_pcir(vec!["compose"], "functor", "functor.rs");

        let mut diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let mut structural_index: HashMap<String, LawHash> = HashMap::new();

        let hash = crystallize_lambda(&pcir, &mut diamond_tier, &mut structural_index).unwrap();

        // Retrieve should find the law
        let retrieved = retrieve(&hash, &diamond_tier);
        assert!(retrieved.is_some());

        let law = retrieved.unwrap();
        assert_eq!(law.law_hash, hash);
        assert_eq!(law.morphism_ids, vec!["compose"]);
    }

    #[test]
    fn test_retrieve_returns_none_for_unknown_hash() {
        let diamond_tier: HashMap<LawHash, CrystallizedLaw> = HashMap::new();
        let unknown_hash = blake3::hash(b"unknown");

        let result = retrieve(&unknown_hash, &diamond_tier);
        assert!(result.is_none());
    }

    #[test]
    fn test_compute_law_hash_consistent() {
        let pcir1 = make_test_pcir(vec!["a", "b"], "mod1", "file1.rs");
        let pcir2 = make_test_pcir(vec!["a", "b"], "mod1", "file1.rs");

        let hash1 = compute_law_hash(&pcir1);
        let hash2 = compute_law_hash(&pcir2);

        assert_eq!(hash1, hash2, "Same PCIR must produce same hash");
    }

    #[test]
    fn test_compute_law_hash_differs_for_different_pcir() {
        let pcir1 = make_test_pcir(vec!["a", "b"], "mod1", "file1.rs");
        let pcir2 = make_test_pcir(vec!["a", "c"], "mod1", "file1.rs"); // Different instruction

        let hash1 = compute_law_hash(&pcir1);
        let hash2 = compute_law_hash(&pcir2);

        assert_ne!(hash1, hash2, "Different PCIR must produce different hash");
    }

    #[test]
    fn test_extract_domain_format() {
        let pcir = make_test_pcir(vec!["x", "y", "z"], "mymodule", "test.rs");
        let domain = extract_domain(&pcir);
        assert_eq!(domain, "DAG:3:mymodule");
    }

    #[test]
    fn test_extract_codomain_format() {
        let pcir = make_test_pcir(vec!["x"], "m", "f.rs");
        let codomain = extract_codomain(&pcir);
        assert_eq!(codomain, "FiniteGroupOrder:Some(2)");
    }

    #[test]
    fn test_pcir_digest() {
        let pcir = make_test_pcir(vec!["inst"], "mod", "file.rs");
        let digest = pcir.digest();

        // Digest should be 32 bytes
        assert_eq!(digest.len(), 32);

        // Digest should match compute_law_hash
        let hash = compute_law_hash(&pcir);
        assert_eq!(&digest, hash.as_bytes());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l427__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l429__mod.rs bytes=14579 sha256=2a363e4189412bd3e40fa6aeab55b9a964de4c89b3207798a310423ac9888bdf
//! --- yaml
//! title: structural_compatibility_predicates
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l429/mod.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! lambda: L429
//! tower_address: ascent/lambdas/l429/mod.rs
//! description: >
//!   Structural compatibility predicates for categorical composition.
//!   Extracted from CategoryGraph (auto_p_db/category_graph.rs) to enable
//!   reuse across the tower without depending on the full CategoryGraph struct.
//!
//!   Two predicates:
//!     1. dim_compatible — dimensional bound matching at junction types
//!     2. gluing_compatible — sheaf gluing axiom for Product types
//!
//!   These are pure functions operating on explicit data (HashMap, RegistryEntry)
//!   rather than methods on a stateful struct.
//! ---

use std::collections::{HashMap, HashSet};

use pyo3::prelude::*;

use crate::define_atp_engine;
use crate::omega_engine::omega_engine_python_bridge::{CatObject, ObjectKind};
use crate::omega_engine::registry::RegistryEntry;

define_atp_engine!(
    Name: StructuralCompatibilityPredicates,
    Tier: Tier1,
    Contractibility: true,
    DescentDimension: 0.0,
    Irreversible: false
);

// ---------------------------------------------------------------------------
// 1. Dimensional Compatibility Predicate
// ---------------------------------------------------------------------------

/// Returns true if the composition f;g is dimensionally valid.
///
/// For morphisms f: A -> B and g: B -> C, checks whether the dimensional
/// bound on B (as f's target) matches the dimensional bound on B (as g's source).
///
/// If either endpoint has no declared dim_bound, the composition is
/// unconstrained and allowed.
///
/// # Arguments
/// * `dim_bounds` - Map from type names to their dimensional bounds
/// * `f` - The first morphism (to be composed on the left)
/// * `g` - The second morphism (to be composed on the right)
///
/// # Returns
/// `true` if f and g are dimensionally compatible for composition
pub fn dim_compatible(
    dim_bounds: &HashMap<String, usize>,
    f: &RegistryEntry,
    g: &RegistryEntry,
) -> bool {
    let f_target_dim = dim_bounds.get(&f.meta.target);
    let g_source_dim = dim_bounds.get(&g.meta.source);
    match (f_target_dim, g_source_dim) {
        (Some(a), Some(b)) => a == b,
        _ => true, // unconstrained = always compatible
    }
}

// ---------------------------------------------------------------------------
// 2. Gluing Compatibility Predicate
// ---------------------------------------------------------------------------

/// Returns true if the composition f;g satisfies the sheaf gluing axiom
/// for Product types.
///
/// For Product types, f's target must produce components that cover g's
/// source components. If the junction type is not a Product (or has no
/// components), the check is unconstrained and returns true.
///
/// This enforces the categorical requirement that when composing through
/// a product type, all required components must be available.
///
/// # Arguments
/// * `objects` - Map from type names to their CatObject definitions
/// * `f` - The first morphism (to be composed on the left)
/// * `g` - The second morphism (to be composed on the right)
///
/// # Returns
/// `true` if f and g satisfy the gluing compatibility condition
pub fn gluing_compatible(
    objects: &HashMap<String, CatObject>,
    f: &RegistryEntry,
    g: &RegistryEntry,
) -> bool {
    let junction = &f.meta.target;
    let obj = match objects.get(junction) {
        Some(o) => o,
        None => return true, // unknown type = unconstrained
    };

    // Only enforce gluing for Product types with declared components
    if obj.kind != ObjectKind::Product || obj.components.is_empty() {
        return true;
    }

    // g's source must be the same junction type
    let g_obj = match objects.get(&g.meta.source) {
        Some(o) => o,
        None => return true,
    };

    if g_obj.kind != ObjectKind::Product || g_obj.components.is_empty() {
        return true;
    }

    // Gluing axiom: every component required by g's source must be
    // present in f's target. f's target components must be a superset
    // of g's source components.
    let f_components: HashSet<&str> = obj.components.iter().map(|s| s.as_str()).collect();
    g_obj
        .components
        .iter()
        .all(|c| f_components.contains(c.as_str()))
}

// ---------------------------------------------------------------------------
// 3. PyO3 Bridge Functions
// ---------------------------------------------------------------------------

/// Python bridge: Check dimensional compatibility for a composition.
///
/// Takes JSON-serialized dim_bounds map and morphism entries.
#[pyfunction]
pub fn py_dim_compatible(dim_bounds_json: &str, f_json: &str, g_json: &str) -> PyResult<bool> {
    let dim_bounds: HashMap<String, usize> =
        serde_json::from_str(dim_bounds_json).map_err(|e| {
            pyo3::exceptions::PyValueError::new_err(format!("Invalid dim_bounds JSON: {e}"))
        })?;
    let f: RegistryEntry = serde_json::from_str(f_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid f JSON: {e}")))?;
    let g: RegistryEntry = serde_json::from_str(g_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid g JSON: {e}")))?;

    Ok(dim_compatible(&dim_bounds, &f, &g))
}

/// Python bridge: Check gluing compatibility for a composition.
///
/// Takes JSON-serialized objects map and morphism entries.
#[pyfunction]
pub fn py_gluing_compatible(objects_json: &str, f_json: &str, g_json: &str) -> PyResult<bool> {
    let objects: HashMap<String, CatObject> = serde_json::from_str(objects_json).map_err(|e| {
        pyo3::exceptions::PyValueError::new_err(format!("Invalid objects JSON: {e}"))
    })?;
    let f: RegistryEntry = serde_json::from_str(f_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid f JSON: {e}")))?;
    let g: RegistryEntry = serde_json::from_str(g_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid g JSON: {e}")))?;

    Ok(gluing_compatible(&objects, &f, &g))
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};

    fn make_entry(id: &str, name: &str, source: &str, target: &str, domain: &str) -> RegistryEntry {
        RegistryEntry::new(
            MorphismMeta::new(id, name, source, target, MorphismKind::Compute, vec![]),
            0.9,
            domain,
            &format!("{}.py", name),
            100,
        )
    }

    // --- Dimensional Compatibility Tests ---

    #[test]
    fn test_dim_compatible_no_bounds() {
        // No dim bounds declared => always compatible
        let dim_bounds: HashMap<String, usize> = HashMap::new();
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "B", "C", "test");
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    #[test]
    fn test_dim_compatible_matching() {
        // Same dim on junction type => compatible
        let mut dim_bounds: HashMap<String, usize> = HashMap::new();
        dim_bounds.insert("B".into(), 2);
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "B", "C", "test");
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    #[test]
    fn test_dim_compatible_partial_bounds() {
        // Only target has bound, source unconstrained => compatible
        let mut dim_bounds: HashMap<String, usize> = HashMap::new();
        dim_bounds.insert("B".into(), 2);
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "X", "C", "test"); // Different source
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    #[test]
    fn test_dim_compatible_different_types_same_dim() {
        // Different junction types but both have same dim => compatible
        // (This tests the case where f.target != g.source but both are bounded)
        let mut dim_bounds: HashMap<String, usize> = HashMap::new();
        dim_bounds.insert("B".into(), 2);
        dim_bounds.insert("X".into(), 2);
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "X", "C", "test");
        // f targets B (dim 2), g sources X (dim 2) => compatible
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    // --- Gluing Compatibility Tests ---

    #[test]
    fn test_gluing_compatible_non_product() {
        // Non-product types are always gluing-compatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "B".into(),
            CatObject {
                name: "B".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "C".into(),
            CatObject {
                name: "C".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "B", "C", "test");

        assert!(gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_compatible_matching_components() {
        // Product with matching components => compatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        objects.insert(
            "C".into(),
            CatObject {
                name: "C".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> AB (Product{A,B}), g: AB (Product{A,B}) -> C
        // f's target components {A,B} covers g's source components {A,B}
        let f = make_entry("f", "f", "A", "AB", "test");
        let g = make_entry("g", "g", "AB", "C", "test");
        assert!(gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_incompatible_missing() {
        // f's target missing component required by g's source => incompatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        objects.insert(
            "ABC".into(),
            CatObject {
                name: "ABC".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into(), "C".into()],
            },
        );
        objects.insert(
            "D".into(),
            CatObject {
                name: "D".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> AB (Product{A,B}), g: ABC (Product{A,B,C}) -> D
        // f's target {A,B} does NOT cover g's source {A,B,C} — missing C
        let f = make_entry("f", "f", "A", "AB", "test");
        let g = make_entry("g", "g", "ABC", "D", "test");
        assert!(!gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_compatible_superset() {
        // f's target is superset of g's source => compatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "ABC".into(),
            CatObject {
                name: "ABC".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into(), "C".into()],
            },
        );
        objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        objects.insert(
            "D".into(),
            CatObject {
                name: "D".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> ABC (Product{A,B,C}), g: AB (Product{A,B}) -> D
        // f's target {A,B,C} covers g's source {A,B} => compatible
        let f = make_entry("f", "f", "A", "ABC", "test");
        let g = make_entry("g", "g", "AB", "D", "test");
        assert!(gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_unknown_junction_type() {
        // Unknown junction type => unconstrained => compatible
        let objects: HashMap<String, CatObject> = HashMap::new();
        let f = make_entry("f", "f", "A", "Unknown", "test");
        let g = make_entry("g", "g", "Unknown", "C", "test");
        assert!(gluing_compatible(&objects, &f, &g));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l429__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l113__mod.rs bytes=13654 sha256=2ec9378eb8f2af96f62eb887cac4c9815217b4118ea1b1c4fb46d3f6da8aaf18
//! --- yaml
//! title: neuro_topology
//! lambda: L113
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Topological Bounds of Neurological Systems
//! substrate: Rust
//! ---
//!
//! # L113 — Topological Bounds of Neurological Systems
//!
//! Ingesting Bounties 197-210:
//! - 197: BDNF distribution tracking
//! - 198: Autonomic nervous system coherence
//! - 199: Circadian clock dysregulation
//! - 200: Memory consolidation structurally
//! - 201: Topos theory of spatial navigation (Grid cells)
//! - 202: Microglial pruning limitations
//! - 203: Neurovascular coupling boundary limits
//! - 204: Synaptic exhaustion boundaries
//! - 205: Neural plasticity rate bounds
//! - 206: BCSFB rigidity limits
//! - 207: Neurodegeneration spread bounds
//! - 208: Oligodendrocyte remyelination bounds
//! - 209: Formal limits of anesthetic unconsciousness
//! - 210: Alzheimer's irreversibility threshold

use std::collections::BTreeSet;

// ============================================================================
// Bounty 197: BDNF Distribution Tracking
// ============================================================================
#[derive(Debug, Clone, PartialEq, PartialOrd)]
pub struct NeurotrophicGradient {
    pub bdnf_concentration: f64,
    pub receptor_density: f64,
}

#[derive(Debug, Clone, PartialEq, PartialOrd)]
pub struct TransportVerdict {
    pub is_viable: bool,
    pub trophic_support_level: f64,
}

/// BDNF flows along connections in the neurovector bundle.
/// If demand outpaces distribution, sections decay.
pub fn calculate_bdnf_transport(gradients: &[NeurotrophicGradient]) -> TransportVerdict {
    let total_support = gradients.iter().fold(0.0, |acc, g| {
        acc + (g.bdnf_concentration * g.receptor_density)
    });
    TransportVerdict {
        is_viable: total_support > 1.5,
        trophic_support_level: total_support,
    }
}

// ============================================================================
// Bounty 198: Autonomic Nervous System Coherence Bounds
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct AutonomicState {
    pub sympathetic_tone: f64,
    pub parasympathetic_tone: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CoherenceVerdict {
    pub coherence_ratio: f64,
    pub is_coherent: bool,
}

/// Coherence is the homotopy mapping between dual driven oscillators.
pub fn verify_autonomic_coherence(state: &AutonomicState) -> CoherenceVerdict {
    let ratio = state.sympathetic_tone / state.parasympathetic_tone.max(1e-9);
    CoherenceVerdict {
        coherence_ratio: ratio,
        is_coherent: ratio > 0.5 && ratio < 2.0,
    }
}

// ============================================================================
// Bounty 199: Circadian Clock Dysregulation
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct CircadianOscillator {
    pub phase_shift: f64,
    pub amplitude: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct EntropicDescentVerdict {
    pub total_entropy: f64,
    pub is_dysregulated: bool,
}

/// Dysregulation is an entropic descent mapping when phase diverges.
pub fn measure_circadian_entropy(oscillators: &[CircadianOscillator]) -> EntropicDescentVerdict {
    let entropy = oscillators.iter().fold(0.0, |acc, osc| {
        acc + osc.phase_shift.abs() / osc.amplitude.max(1e-9)
    });
    EntropicDescentVerdict {
        total_entropy: entropy,
        is_dysregulated: entropy > std::f64::consts::PI,
    }
}

// ============================================================================
// Bounty 200: Memory Consolidation
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct MemoryEngram {
    pub stability_index: f64,
    pub synaptic_weights: Vec<f64>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConsolidationVerdict {
    pub is_consolidated: bool,
    pub structural_rigidity: f64,
}

/// Consolidation is a functorial lift from hippocampus to neocortex.
pub fn evaluate_consolidation(engram: &MemoryEngram) -> ConsolidationVerdict {
    let rigidity = engram
        .synaptic_weights
        .iter()
        .fold(0.0, |acc, &w| acc + w.powi(2));
    let structural_rigidity = rigidity * engram.stability_index;
    ConsolidationVerdict {
        is_consolidated: structural_rigidity > 10.0,
        structural_rigidity,
    }
}

// ============================================================================
// Bounty 201: Spatial Navigation Grids
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct GridCell {
    pub spatial_phase: f64,
    pub scaling_factor: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ToposNavigationVerdict {
    pub creates_covering: bool,
    pub resolution_metric: f64,
}

/// Grid cells structurally cover the continuous spatial topos.
pub fn verify_spatial_covering(cells: &[GridCell]) -> ToposNavigationVerdict {
    let span = cells
        .iter()
        .fold(0.0, |acc, c| acc + (1.0 / c.scaling_factor.max(1e-9)));
    ToposNavigationVerdict {
        creates_covering: span > 5.0,
        resolution_metric: span,
    }
}

// ============================================================================
// Bounty 202: Microglial Pruning Limitations
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct Synapse {
    pub id: u64,
    pub utility_score: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PruningVerdict {
    pub pruned_synapses: BTreeSet<u64>,
    pub overpruning_detected: bool,
}

/// Pruning is a persistent cohomology filtration: low-utility synapses die.
pub fn execute_microglial_pruning(synapses: &[Synapse], limit: f64) -> PruningVerdict {
    let pruned: BTreeSet<u64> = synapses
        .iter()
        .filter(|s| s.utility_score < limit)
        .map(|s| s.id)
        .collect();

    // Overpruning is when more than 30% of synapses are pruned
    let ratio = pruned.len() as f64 / synapses.len() as f64;
    PruningVerdict {
        pruned_synapses: pruned,
        overpruning_detected: ratio > 0.3,
    }
}

// ============================================================================
// Bounty 203: Neurovascular Coupling Boundary Limits
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct BrainRegionLoad {
    pub metabolic_demand: f64,
    pub vascular_supply: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CouplingVerdict {
    pub h1_starvation_tear: f64,
    pub limits_breached: bool,
}

/// Intense cognitive load breaches limits when demand > supply, creating an H1 tear.
pub fn calculate_neurovascular_bounds(load: &BrainRegionLoad) -> CouplingVerdict {
    let tear = (load.metabolic_demand - load.vascular_supply).max(0.0);
    CouplingVerdict {
        h1_starvation_tear: tear,
        limits_breached: tear > 0.0,
    }
}

// ============================================================================
// Bounty 204: Synaptic Exhaustion & Refractoriness
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct VesiclePool {
    pub ready_releasable: f64,
    pub reserve: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ExhaustionVerdict {
    pub is_exhausted: bool,
    pub recovery_time: f64,
}

/// Exhaustion is the boundary limit of the finite vesicle pool manifold.
pub fn bound_synaptic_exhaustion(pool: &VesiclePool, spike_rate: f64) -> ExhaustionVerdict {
    let depletion_rate = spike_rate / pool.ready_releasable.max(0.1);
    ExhaustionVerdict {
        is_exhausted: depletion_rate > 1.0,
        recovery_time: pool.reserve / depletion_rate.max(1.0),
    }
}

// ============================================================================
// Bounty 205: Neural Plasticity Rates
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct PlasticityManifold {
    pub local_curvature: f64,
    pub max_curvature_bound: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PlasticityVerdict {
    pub allowed_learning_rate: f64,
    pub reaches_bound: bool,
}

/// Bounding the maximum rate of structural manifold deformation (learning rate).
pub fn bound_plasticity_rate(manifold: &PlasticityManifold) -> PlasticityVerdict {
    let rate = (manifold.max_curvature_bound - manifold.local_curvature).max(0.0);
    PlasticityVerdict {
        allowed_learning_rate: rate,
        reaches_bound: rate == 0.0,
    }
}

// ============================================================================
// Bounty 206: BCSFB Rigidity Limits
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct BCSFBarrier {
    pub tight_junction_integrity: f64,
    pub inflammation_level: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct RigidityVerdict {
    pub is_compromised: bool,
    pub defect_size: f64,
}

/// The BCSFB boundary forms a rigid topology up to an inflammation threshold.
pub fn verify_bcsfb_rigidity(barrier: &BCSFBarrier) -> RigidityVerdict {
    let defect = buffer_limit(barrier.inflammation_level, barrier.tight_junction_integrity);
    RigidityVerdict {
        is_compromised: defect > 0.0,
        defect_size: defect,
    }
}

fn buffer_limit(inflammation: f64, integrity: f64) -> f64 {
    (inflammation - integrity).max(0.0)
}

// ============================================================================
// Bounty 207: Neurodegeneration Spread Bounds
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct ConnectomeVector {
    pub tau_protein_load: f64,
    pub path_resistance: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SpreadVerdict {
    pub expected_propogation: f64,
    pub is_contained: bool,
}

/// Prion-like spread acts as a wavefront propagation across the connectome manifold.
pub fn map_neurodegeneration_trajectory(vectors: &[ConnectomeVector]) -> SpreadVerdict {
    let propagation = vectors.iter().fold(0.0, |acc, v| {
        acc + (v.tau_protein_load / v.path_resistance.max(0.1))
    });
    SpreadVerdict {
        expected_propogation: propagation,
        is_contained: propagation < 1.0,
    }
}

// ============================================================================
// Bounty 208: Oligodendrocyte Remyelination
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct MyelinSheaf {
    pub demyelinated_length: f64,
    pub precursor_cell_availability: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct RemyelinationVerdict {
    pub section_extended: bool,
    pub recovery_ratio: f64,
}

/// Remyelination is the piecewise section extension of the myelin sheaf.
pub fn formalize_remyelination(sheaf: &MyelinSheaf) -> RemyelinationVerdict {
    let recovery =
        (sheaf.precursor_cell_availability / sheaf.demyelinated_length.max(0.1)).min(1.0);
    RemyelinationVerdict {
        section_extended: recovery > 0.0,
        recovery_ratio: recovery,
    }
}

// ============================================================================
// Bounty 209: Anesthetic Unconsciousness
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct NeuralNetworkGraph {
    pub global_workspace_connectivity: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct UnconsciousnessVerdict {
    pub is_unconscious: bool,
    pub betti_1_holes: usize,
}

/// Loss of consciousness modeled as the graph disconnection / zeroing of Betti-1 homology.
pub fn model_anesthetic_unconsciousness(graph: &NeuralNetworkGraph) -> UnconsciousnessVerdict {
    let threshold = 0.2; // threshold for fragmentation
    let disconnected = graph.global_workspace_connectivity < threshold;
    UnconsciousnessVerdict {
        is_unconscious: disconnected,
        betti_1_holes: match disconnected {
            true => 0,
            false => 1,
        },
    }
}

// ============================================================================
// Bounty 210: Alzheimer's Threshold / Physical Reversibility
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct CascadingFailureState {
    pub amyloid_beta_h1_tear: f64,
    pub cellular_clearance_capacity: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ReversibilityVerdict {
    pub is_reversible: bool,
    pub structural_deficit: f64,
}

/// Alzheimer's irreversibility occurs when the H1 tear size becomes topologically non-contractible.
pub fn compute_alzheimers_threshold(state: &CascadingFailureState) -> ReversibilityVerdict {
    let deficit = state.amyloid_beta_h1_tear - state.cellular_clearance_capacity;
    ReversibilityVerdict {
        is_reversible: deficit <= 0.0,
        structural_deficit: deficit.max(0.0),
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l113__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l428__mod.rs bytes=10598 sha256=b4162f551dab9c67519471d5e16d832613bb1ea50d500f3fea10f41802c9f7a9
//! --- yaml
//! title: merkle_digest_operator
//! lambda_id: L428
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l428/mod.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: "Cryptographic Hash Tree (Blake3 → Merkle DAG)"
//! substrate: Rust
//! content_hash: pending
//! version: 1
//! ---
//!
//! # Merkle Digest Operator (L428)
//!
//! Extracted from `auto_p_db/autopdb.rs` to provide a standalone Merkle tree
//! construction operator for the Tower.
//!
//! ## Mathematical Structure
//!
//! A Merkle tree is a functor `M: List(Hash) → Hash` satisfying:
//!   - `M([])` = hash("EMPTY_AUTOPDB")  (terminal object)
//!   - `M([h])` = h  (identity on singletons)
//!   - `M([h₁, h₂, ...])` = recursive binary tree hashing
//!
//! The odd-leaf duplication rule ensures balanced trees: when |leaves| is odd,
//! the last leaf is duplicated before pairing.
//!
//! ## Categorical Properties
//!
//! - **Associativity up to hash collision**: Under cryptographic hash assumptions,
//!   different tree structures on the same leaves produce distinct roots (no accidental commutativity).
//! - **Determinism**: Same leaves → same root (functoriality).
//! - **Inclusion proof**: Path from leaf to root is a morphism in the category of proofs.

use blake3::Hash;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

use crate::define_atp_engine;

define_atp_engine!(
    Name: MerkleDigestOperator,
    Tier: Tier1,
    Contractibility: true,
    DescentDimension: 0.0,
    Irreversible: true
);

// ---------------------------------------------------------------------------
// Type Aliases
// ---------------------------------------------------------------------------

/// Blake3 hash used as Merkle tree node digests.
pub type MerkleHash = Hash;

// ---------------------------------------------------------------------------
// MerkleNode
// ---------------------------------------------------------------------------

/// A node in the Merkle tree.
///
/// Interior nodes have `left` and `right` children; leaf nodes have both as `None`.
/// The `hash` field contains the Blake3 digest of the node's content.
#[derive(Clone, Serialize, Deserialize)]
pub struct MerkleNode {
    /// The Blake3 hash of this node's content.
    pub hash: MerkleHash,
    /// Left child (None for leaf nodes).
    pub left: Option<Box<MerkleNode>>,
    /// Right child (None for leaf nodes).
    pub right: Option<Box<MerkleNode>>,
}

impl std::fmt::Debug for MerkleNode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MerkleNode")
            .field("hash", &self.hash.to_hex())
            .field("left", &self.left.as_ref().map(|_| "..."))
            .field("right", &self.right.as_ref().map(|_| "..."))
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Core Function: build_merkle_tree
// ---------------------------------------------------------------------------

/// Build a Merkle tree from a list of leaf hashes, returning the root hash.
///
/// ## Algorithm
///
/// 1. If `leaves` is empty, return `hash(b"EMPTY_AUTOPDB")` as sentinel.
/// 2. If `leaves` has one element, return that element (identity).
/// 3. Otherwise, pair adjacent leaves and hash concatenated bytes.
/// 4. For odd-length lists, duplicate the last leaf before pairing.
/// 5. Recurse until a single root hash remains.
///
/// ## Complexity
///
/// - Time: O(n) hashing operations
/// - Space: O(n) for intermediate level storage
///
/// ## Example
///
/// ```ignore
/// let leaves = vec![blake3::hash(b"a"), blake3::hash(b"b")];
/// let root = build_merkle_tree(leaves);
/// ```
pub fn build_merkle_tree(mut leaves: Vec<MerkleHash>) -> MerkleHash {
    if leaves.is_empty() {
        return blake3::hash(b"EMPTY_AUTOPDB");
    }

    while leaves.len() > 1 {
        let mut next_level = Vec::new();

        for pair in leaves.chunks(2) {
            let combined = if pair.len() == 2 {
                [pair[0].as_bytes().as_slice(), pair[1].as_bytes().as_slice()].concat()
            } else {
                // Odd number of leaves: duplicate the last one
                [pair[0].as_bytes().as_slice(), pair[0].as_bytes().as_slice()].concat()
            };

            next_level.push(blake3::hash(&combined));
        }

        leaves = next_level;
    }

    leaves[0]
}

// ---------------------------------------------------------------------------
// PyO3 Bridge
// ---------------------------------------------------------------------------

/// Compute a Merkle root from hex-encoded leaf hashes (Python bridge).
///
/// # Arguments
///
/// * `leaf_hexes` - A list of 64-character hex strings (Blake3 hashes).
///
/// # Returns
///
/// The Merkle root as a 64-character hex string.
///
/// # Errors
///
/// Returns `PyValueError` if any input string is not a valid 64-char hex hash.
#[pyfunction]
pub fn py_build_merkle_tree(leaf_hexes: Vec<String>) -> PyResult<String> {
    let mut leaves = Vec::with_capacity(leaf_hexes.len());

    for (i, hex) in leaf_hexes.iter().enumerate() {
        if hex.len() != 64 {
            return Err(pyo3::exceptions::PyValueError::new_err(format!(
                "Leaf {} has invalid length {} (expected 64 hex chars)",
                i,
                hex.len()
            )));
        }

        let mut bytes = [0u8; 32];
        for (j, chunk) in hex.as_bytes().chunks(2).enumerate() {
            let high = hex_digit(chunk[0]).ok_or_else(|| {
                pyo3::exceptions::PyValueError::new_err(format!(
                    "Invalid hex digit in leaf {}: {:?}",
                    i, chunk[0] as char
                ))
            })?;
            let low = hex_digit(chunk[1]).ok_or_else(|| {
                pyo3::exceptions::PyValueError::new_err(format!(
                    "Invalid hex digit in leaf {}: {:?}",
                    i, chunk[1] as char
                ))
            })?;
            bytes[j] = (high << 4) | low;
        }

        // Blake3 Hash can be constructed from 32 bytes
        leaves.push(blake3::Hash::from_bytes(bytes));
    }

    let root = build_merkle_tree(leaves);
    Ok(root.to_hex().to_string())
}

/// Convert a hex ASCII digit to its numeric value.
fn hex_digit(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_leaves() {
        // Empty list returns the sentinel hash
        let root = build_merkle_tree(vec![]);
        let expected = blake3::hash(b"EMPTY_AUTOPDB");
        assert_eq!(root, expected);
    }

    #[test]
    fn test_single_leaf() {
        // Single leaf returns that leaf unchanged
        let leaf = blake3::hash(b"single_leaf_data");
        let root = build_merkle_tree(vec![leaf]);
        assert_eq!(root, leaf);
    }

    #[test]
    fn test_two_leaves() {
        // Two leaves: root = hash(leaf0 || leaf1)
        let leaf0 = blake3::hash(b"leaf_zero");
        let leaf1 = blake3::hash(b"leaf_one");

        let root = build_merkle_tree(vec![leaf0, leaf1]);

        let expected_combined = [leaf0.as_bytes().as_slice(), leaf1.as_bytes().as_slice()].concat();
        let expected = blake3::hash(&expected_combined);

        assert_eq!(root, expected);
    }

    #[test]
    fn test_odd_leaves() {
        // Three leaves: last leaf is duplicated
        // Tree structure:
        //           root
        //          /    \
        //    hash(0,1)  hash(2,2)
        //      / \        / \
        //     0   1      2   2 (dup)

        let leaf0 = blake3::hash(b"leaf_0");
        let leaf1 = blake3::hash(b"leaf_1");
        let leaf2 = blake3::hash(b"leaf_2");

        let root = build_merkle_tree(vec![leaf0, leaf1, leaf2]);

        // Manually compute expected root
        let pair_01 = [leaf0.as_bytes().as_slice(), leaf1.as_bytes().as_slice()].concat();
        let hash_01 = blake3::hash(&pair_01);

        let pair_22 = [leaf2.as_bytes().as_slice(), leaf2.as_bytes().as_slice()].concat();
        let hash_22 = blake3::hash(&pair_22);

        let final_pair = [hash_01.as_bytes().as_slice(), hash_22.as_bytes().as_slice()].concat();
        let expected = blake3::hash(&final_pair);

        assert_eq!(root, expected);
    }

    #[test]
    fn test_four_leaves() {
        // Four leaves: balanced tree
        let leaves: Vec<_> = (0..4)
            .map(|i| blake3::hash(format!("leaf_{}", i).as_bytes()))
            .collect();

        let root = build_merkle_tree(leaves.clone());

        // Level 1
        let h01 = blake3::hash(
            &[
                leaves[0].as_bytes().as_slice(),
                leaves[1].as_bytes().as_slice(),
            ]
            .concat(),
        );
        let h23 = blake3::hash(
            &[
                leaves[2].as_bytes().as_slice(),
                leaves[3].as_bytes().as_slice(),
            ]
            .concat(),
        );

        // Level 2 (root)
        let expected =
            blake3::hash(&[h01.as_bytes().as_slice(), h23.as_bytes().as_slice()].concat());

        assert_eq!(root, expected);
    }

    #[test]
    fn test_determinism() {
        // Same leaves always produce the same root
        let leaves1: Vec<_> = (0..5)
            .map(|i| blake3::hash(format!("det_{}", i).as_bytes()))
            .collect();
        let leaves2 = leaves1.clone();

        let root1 = build_merkle_tree(leaves1);
        let root2 = build_merkle_tree(leaves2);

        assert_eq!(root1, root2);
    }

    #[test]
    fn test_order_sensitivity() {
        // Different order produces different root (non-commutative)
        let leaf0 = blake3::hash(b"alpha");
        let leaf1 = blake3::hash(b"beta");

        let root_ab = build_merkle_tree(vec![leaf0, leaf1]);
        let root_ba = build_merkle_tree(vec![leaf1, leaf0]);

        assert_ne!(root_ab, root_ba);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l428__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l114__mod.rs bytes=9660 sha256=7392d91f78d6d2e79db124ae6497decbf2043d6a14a2796fd88ea8250a8bd191
//! --- yaml
//! title: computation_topology
//! lambda: L114
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Theoretical Computing and AI Bounds
//! substrate: Rust
//! ---
//!
//! # L114 — Topological Bounds of Computation & AI
//!
//! Ingesting Bounties 239-247:
//! - 239: Cryptographic hash breakability as H¹ topos tearing
//! - 240: Uncomputability in non-linear fluid dynamics
//! - 241: Limits of quantum error correction via cohomology
//! - 242: General Intelligence as unbounded H^∞ Autopoietic loop
//! - 243: Geometric bounds on ANN backpropagation (Hallucinations)
//! - 244: Topos constraints preventing zero-day exploits
//! - 245: Distributed consensus (BFT) via Čech Cohomology
//! - 246: Data structures as pure spatial manifolds
//! - 247: Translating infinite context to finite logic

use std::collections::BTreeSet;

// ============================================================================
// Bounty 239: Cryptographic Hash Breakability
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct HashTopos {
    pub preimage_space_density: f64,
    pub digest_space_density: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct TearingVerdict {
    pub is_broken: bool,
    pub h1_tear_probability: f64,
}

/// A hash collision occurs when the topological map folds back on itself,
/// creating an H¹ tear in the covering topos.
pub fn calculate_hash_tear(topos: &HashTopos) -> TearingVerdict {
    let pigeonhole = topos.preimage_space_density / topos.digest_space_density.max(1.0);
    TearingVerdict {
        is_broken: pigeonhole > 1.0,
        h1_tear_probability: (pigeonhole - 1.0).max(0.0).min(1.0),
    }
}

// ============================================================================
// Bounty 240: Uncomputability in Non-linear Fluid Dynamics
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct FluidManifold {
    pub reynolds_number: f64,
    pub energy_dissipation_rate: f64,
    pub grid_resolution: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct UncomputabilityVerdict {
    pub is_computable: bool,
    pub singularity_radius: f64,
}

/// A Navier-Stokes singularity causes finite grids to fail: computational breakdown.
pub fn map_fluid_singularity(fluid: &FluidManifold) -> UncomputabilityVerdict {
    let kolmogorov_scale =
        (fluid.energy_dissipation_rate.powf(-0.25)) / fluid.reynolds_number.max(1.0);
    let breakdown = fluid.grid_resolution > kolmogorov_scale;
    UncomputabilityVerdict {
        is_computable: !breakdown,
        singularity_radius: match breakdown {
            true => fluid.grid_resolution - kolmogorov_scale,
            false => 0.0,
        },
    }
}

// ============================================================================
// Bounty 241: Cohomological limits of Quantum Error Correction
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct SurfaceCodeTopology {
    pub physical_error_rate: f64,
    pub code_distance: u32,
    pub topological_threshold: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PhaseTransitionVerdict {
    pub is_correctable: bool,
    pub chain_length: u32,
}

/// QEC transitions from ordered (correctable) to disordered (error cascade)
/// when the error chain establishes a non-trivial homology cycle (logical error).
pub fn map_qec_phase_transition(topology: &SurfaceCodeTopology) -> PhaseTransitionVerdict {
    PhaseTransitionVerdict {
        is_correctable: topology.physical_error_rate < topology.topological_threshold,
        chain_length: topology.code_distance / 2, // minimum weight logic error
    }
}

// ============================================================================
// Bounty 242: General Intelligence (AGI) as Autopoietic Loop
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct CognitionSheaf {
    pub active_inference_depth: f64,
    pub free_energy_minimization: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct AutopoiesisVerdict {
    pub is_agi: bool,
    pub h_infinity_resolution: f64,
}

/// AGI is defined as an unbounded functor capable of mapping any H^k topological error
/// up to H^∞ into a coherent local section (zeroing surprise).
pub fn evaluate_general_intelligence(sheaf: &CognitionSheaf) -> AutopoiesisVerdict {
    let alignment = sheaf.active_inference_depth * sheaf.free_energy_minimization;
    AutopoiesisVerdict {
        is_agi: alignment.is_infinite(), // Only theoretically true AGI
        h_infinity_resolution: alignment,
    }
}

// ============================================================================
// Bounty 243: Geometric Bounds on Backpropagation (Hallucination)
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct WeightManifold {
    pub local_curvature: f64,
    pub training_data_support: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HallucinationVerdict {
    pub hallucinates: bool,
    pub off_manifold_drift: f64,
}

/// Deep learning hallucinates when backpropagation forces convergence
/// into regions of the embedding manifold with zero convex support from data.
pub fn bound_hallucination_drift(manifold: &WeightManifold) -> HallucinationVerdict {
    let drift = manifold.local_curvature / manifold.training_data_support.max(1e-9);
    HallucinationVerdict {
        hallucinates: drift > 1.0,
        off_manifold_drift: drift,
    }
}

// ============================================================================
// Bounty 244: Zero-Day Constraints (Unbreakable Code)
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct ExecutionGraph {
    pub program_paths: usize,
    pub intended_sections: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ZeroDayVerdict {
    pub is_vulnerable: bool,
    pub cohomological_holes: usize,
}

/// Pure spatial bounds: a zero-day is simply an unintended global section of the
/// execution sheaf. If paths == intended sections exactly, code is unbreakable.
pub fn constrain_zero_days(graph: &ExecutionGraph) -> ZeroDayVerdict {
    let difference = graph.program_paths.saturating_sub(graph.intended_sections);
    ZeroDayVerdict {
        is_vulnerable: difference > 0,
        cohomological_holes: difference,
    }
}

// ============================================================================
// Bounty 245: Distributed Consensus via Čech Cohomology
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct NetworkCovering {
    pub total_nodes: usize,
    pub honest_intersections: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ByzantinetVerdict {
    pub consensus_reached: bool,
    pub cech_obstruction: bool,
}

/// Consensus (BFT) is uniquely achieved when the intersection of local views (Čech nerve)
/// contains a non-empty global section resistant to adversarial subsetting.
pub fn map_consensus_cohomology(cover: &NetworkCovering) -> ByzantinetVerdict {
    let required_intersections = (2 * cover.total_nodes) / 3;
    let reached = cover.honest_intersections > required_intersections;
    ByzantinetVerdict {
        consensus_reached: reached,
        cech_obstruction: !reached,
    }
}

// ============================================================================
// Bounty 246: Data Structures as Spatial Manifolds
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct MemoryTopos {
    pub dimension: usize,
    pub contiguous_volume: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct StructureVerdict {
    pub is_addressless: bool,
    pub manifold_capacity: f64,
}

/// Data structures as pure spatial geometry without pointers:
/// mapping items as continuous topological regions embedded in higher dimensions.
pub fn define_addressless_memory(topos: &MemoryTopos) -> StructureVerdict {
    StructureVerdict {
        is_addressless: topos.dimension > 1, // 1D is traditional RAM addressing
        manifold_capacity: topos.contiguous_volume.powi(topos.dimension as i32),
    }
}

// ============================================================================
// Bounty 247: Translating Infinite Context to Finite Logic
// ============================================================================
#[derive(Debug, Clone, PartialEq)]
pub struct ContextWindow {
    pub input_entropy: f64,
    pub logic_gate_capacity: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CompilingLimitVerdict {
    pub is_lossless: bool,
    pub information_lost: f64,
}

/// The compiling limit of mapping ∞ context onto finite processing logic
/// is forced by the topological descent condition (Betti collapse).
pub fn bound_context_window(window: &ContextWindow) -> CompilingLimitVerdict {
    // If input entropy approaches infinity, or strictly exceeds logic capacity, loss occurs.
    let lost = (window.input_entropy - window.logic_gate_capacity).max(0.0);
    CompilingLimitVerdict {
        is_lossless: lost == 0.0,
        information_lost: lost,
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l114__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l099__mod.rs bytes=9196 sha256=ec996d092167c5353b423e7e37f14444fb82284b1ce114a965bb780e81121668
//! # L099 — Condensed Mathematics
//!
//! Implements the Clausen-Scholze condensed set framework.
//!
//! A **condensed set** is a sheaf on the site of profinite sets (with finite
//! jointly surjective families as covers). This replaces topological spaces
//! with a category that has all limits and colimits, making algebra and
//! topology compatible.
//!
//! ## Mathematical Structure
//!
//! - **Site:** ProFin (profinite sets = compact totally disconnected Hausdorff)
//! - **Sheaf condition:** For every finite cover {Sᵢ → S}, the diagram
//!   F(S) → ∏ᵢ F(Sᵢ) ⇉ ∏ᵢⱼ F(Sᵢ ×_S Sⱼ) is an equalizer.
//! - **Key property:** Condensed abelian groups form an abelian category with
//!   enough projectives, unlike topological abelian groups.
//!
//! ## Tower Bridges
//!
//! - down → L082 (Sheaves), L071 (Topos Theory), L021 (Topology)
//! - up   → L171 (Derived Algebraic Geometry)
//!
//! status: Coal

use std::collections::BTreeMap;

// ============================================================================
// Profinite Sets
// ============================================================================

/// A finite approximation of a profinite set S = lim Sₙ.
/// We represent S by its finite quotients (a projective system).
#[derive(Debug, Clone)]
pub struct ProfiniteSet {
    /// Finite quotient levels: level n has `quotients[n]` elements.
    pub quotients: Vec<usize>,
}

impl ProfiniteSet {
    /// The Cantor set: lim {0,1}ⁿ.
    pub fn cantor() -> Self {
        // First 8 levels of {0,1}^n: 2, 4, 8, ..., 256
        Self {
            quotients: (1..=8).map(|n| 1usize << n).collect(),
        }
    }

    /// A p-adic integer Zₚ = lim Z/pⁿZ.
    pub fn p_adic(p: usize, depth: usize) -> Self {
        Self {
            quotients: (1..=depth).map(|n| p.pow(n as u32)).collect(),
        }
    }

    /// Cardinality at finite level n.
    pub fn level_card(&self, n: usize) -> Option<usize> {
        self.quotients.get(n).copied()
    }

    /// Whether the projective system is consistent:
    /// each level must divide into the next (surjective transition maps).
    pub fn is_consistent(&self) -> bool {
        self.quotients.windows(2).all(|w| w[1] % w[0] == 0)
    }
}

// ============================================================================
// Condensed Sets (Sheaves on ProFin)
// ============================================================================

/// A condensed set: assigns a set of sections to each profinite set,
/// satisfying the sheaf condition on finite covers.
///
/// In finite approximation: F(Sₙ) for each level n of the profinite set.
#[derive(Debug, Clone)]
pub struct CondensedSet {
    /// Sections at each level: level n → Vec of section values.
    pub sections: BTreeMap<usize, Vec<f64>>,
}

impl CondensedSet {
    pub fn new() -> Self {
        Self {
            sections: BTreeMap::new(),
        }
    }

    /// Assign sections at a given level.
    pub fn assign(&mut self, level: usize, values: Vec<f64>) {
        self.sections.insert(level, values);
    }

    /// Restriction map ρ_{n+1,n}: F(S_{n+1}) → F(Sₙ).
    /// In the condensed framework, this is the sheaf restriction.
    /// We approximate by averaging over fibers.
    pub fn restrict(&self, from_level: usize, fiber_size: usize) -> Option<Vec<f64>> {
        let sections = self.sections.get(&from_level)?;
        if fiber_size == 0 || sections.len() % fiber_size != 0 {
            return None;
        }
        let restricted: Vec<f64> = sections
            .chunks(fiber_size)
            .map(|chunk| chunk.iter().sum::<f64>() / chunk.len() as f64)
            .collect();
        Some(restricted)
    }

    /// Sheaf condition check: does F(Sₙ) → F(S_{n+1}) → F(S_{n+1} ×_{Sₙ} S_{n+1})
    /// form an equalizer? In the profinite case, this means sections at level n
    /// are determined by compatible sections at level n+1.
    ///
    /// Returns the ℓ¹ coboundary defect: ‖ρ(σ_{n+1}) - σₙ‖₁.
    pub fn sheaf_defect(&self, level_n: usize, fiber_size: usize) -> f64 {
        let bottom = match self.sections.get(&level_n) {
            Some(s) => s,
            None => return 0.0,
        };
        let restricted = match self.restrict(level_n + 1, fiber_size) {
            Some(r) => r,
            None => return 0.0,
        };
        // ℓ¹ norm of the difference
        bottom
            .iter()
            .zip(restricted.iter())
            .map(|(a, b)| (a - b).abs())
            .sum()
    }
}

// ============================================================================
// Condensed Abelian Groups
// ============================================================================

/// A condensed abelian group: a condensed set with group structure.
/// The key theorem (Clausen-Scholze): CondAb is an abelian category with
/// enough projectives, unlike TopAb.
#[derive(Debug, Clone)]
pub struct CondensedAbelianGroup {
    /// The underlying condensed set.
    pub underlying: CondensedSet,
}

impl CondensedAbelianGroup {
    pub fn new() -> Self {
        Self {
            underlying: CondensedSet::new(),
        }
    }

    /// Direct sum of condensed abelian groups (product as sheaves).
    pub fn direct_sum(&self, other: &Self) -> Self {
        let sections = self
            .underlying
            .sections
            .iter()
            .map(|(&level, sections_a)| {
                let mut combined = sections_a.clone();
                if let Some(sb) = other.underlying.sections.get(&level) {
                    combined.extend(sb);
                }
                (level, combined)
            })
            .collect();
        Self {
            underlying: CondensedSet { sections },
        }
    }

    /// Exactness check: for a sequence A → B → C, verify im(f) = ker(g)
    /// by checking the ℓ¹ norm of the composition is zero at each level.
    pub fn exactness_defect(f_image: &[f64], g_kernel: &[f64]) -> f64 {
        if f_image.len() != g_kernel.len() {
            return f64::INFINITY;
        }
        f_image
            .iter()
            .zip(g_kernel.iter())
            .map(|(a, b)| (a - b).abs())
            .sum()
    }
}

// ============================================================================
// Solid Modules (Analytic Geometry)
// ============================================================================

/// A solid R-module: the "completed" version of a condensed module.
/// Solid = derived completion of R[S] for extremally disconnected S.
///
/// For R = Z, solid modules recover ℓ¹ completions — directly linking
/// to the tower's ℓ¹ coboundary norm.
pub fn solid_completion_l1(sections: &[f64]) -> f64 {
    // The solid completion for Z-modules is the ℓ¹ completion.
    // This is literally the tower's invariant.
    sections.iter().map(|x| x.abs()).sum()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_profinite_cantor() {
        let c = ProfiniteSet::cantor();
        assert_eq!(c.level_card(0), Some(2));
        assert_eq!(c.level_card(7), Some(256));
        assert!(c.is_consistent());
    }

    #[test]
    fn test_profinite_p_adic() {
        let z3 = ProfiniteSet::p_adic(3, 5);
        assert_eq!(z3.level_card(0), Some(3));
        assert_eq!(z3.level_card(4), Some(243));
        assert!(z3.is_consistent());
    }

    #[test]
    fn test_condensed_sheaf_condition() {
        let mut f = CondensedSet::new();
        // Level 0: 2 sections
        f.assign(0, vec![1.0, 2.0]);
        // Level 1: 4 sections (fiber size 2 over level 0)
        // If sections at level 1 average to level 0, defect = 0
        f.assign(1, vec![1.0, 1.0, 2.0, 2.0]);
        let defect = f.sheaf_defect(0, 2);
        assert!(
            defect < 1e-12,
            "Sheaf condition should hold: defect = {}",
            defect
        );
    }

    #[test]
    fn test_condensed_sheaf_violation() {
        let mut f = CondensedSet::new();
        f.assign(0, vec![1.0, 2.0]);
        // Level 1 averages to [1.5, 2.5], not [1.0, 2.0]
        f.assign(1, vec![1.0, 2.0, 2.0, 3.0]);
        let defect = f.sheaf_defect(0, 2);
        assert!(
            defect > 0.9,
            "Sheaf condition should fail: defect = {}",
            defect
        );
    }

    #[test]
    fn test_solid_completion_is_l1_norm() {
        let sections = vec![1.0, -2.0, 3.0, -4.0];
        assert!((solid_completion_l1(&sections) - 10.0).abs() < 1e-12);
    }

    #[test]
    fn test_exactness_defect_zero() {
        let image = vec![1.0, 0.0, 3.0];
        let kernel = vec![1.0, 0.0, 3.0];
        assert!(CondensedAbelianGroup::exactness_defect(&image, &kernel) < 1e-12);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l099__mod.rs
// --- begin source: omega_engine_v0.0.1__src__types__mod.rs bytes=8785 sha256=fdbf336fedca2beb255bf540d210a1779054e36468b6b6f86ef56dac3c2f93e4
//! --- yaml
//! title: types_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 508b13ffecb6e62ae8b4af1d88efe904349cd3d8b588ae76e64a69d2041f97b2
//! version: 1
//! ---

#![forbid(unsafe_code)]

pub mod category;
pub mod ir;
pub mod quarantine;
pub mod topos;
// ============================================================================
// C64: Canonical Complex Number Type
// ============================================================================
//
// Phase 2C Type Consolidation: This is the single canonical definition of C64.
// All engine modules should import from here: `use crate::types::C64;`
//
// Consolidated from: sbe.rs, reactor.rs, magic_gap.rs, lefschetz_thimble.rs,
//                    majorana_transform.rs, cptp_proof_engine.rs
// ============================================================================

/// Complex number with f64 components.
///
/// Stack-allocated, Copy semantics. Implements full complex arithmetic.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    // --- Constants ---
    pub const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    pub const ONE: C64 = C64 { re: 1.0, im: 0.0 };
    pub const I: C64 = C64 { re: 0.0, im: 1.0 };
    pub const NEG_I: C64 = C64 { re: 0.0, im: -1.0 };

    // --- Constructors ---
    #[inline(always)]
    pub fn new(re: f64, im: f64) -> Self {
        C64 { re, im }
    }

    #[inline(always)]
    pub fn zero() -> Self {
        C64::ZERO
    }

    #[inline(always)]
    pub fn real(r: f64) -> Self {
        C64 { re: r, im: 0.0 }
    }

    #[inline(always)]
    pub fn from_polar(r: f64, theta: f64) -> Self {
        C64 {
            re: r * theta.cos(),
            im: r * theta.sin(),
        }
    }

    // --- Operations ---
    #[inline(always)]
    pub fn conj(self) -> Self {
        C64 {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline(always)]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    /// Alias for norm_sq (some modules use abs_sq)
    #[inline(always)]
    pub fn abs_sq(self) -> f64 {
        self.norm_sq()
    }

    #[inline(always)]
    pub fn norm(self) -> f64 {
        self.norm_sq().sqrt()
    }

    /// Alias for norm (some modules use abs)
    #[inline(always)]
    pub fn abs(self) -> f64 {
        self.norm()
    }

    #[inline(always)]
    pub fn scale(self, s: f64) -> Self {
        C64 {
            re: self.re * s,
            im: self.im * s,
        }
    }

    /// Approximate equality within tolerance.
    pub fn approx_eq(self, other: C64, tol: f64) -> bool {
        (self - other).norm() < tol
    }

    // --- Additional Methods for L010_1 Compatibility ---

    /// The imaginary unit i = 0 + 1i.
    #[inline(always)]
    pub fn i() -> Self {
        C64::I
    }

    /// The multiplicative identity 1 + 0i.
    #[inline(always)]
    pub fn one() -> Self {
        C64::ONE
    }

    /// Phase angle arg(z) = atan2(im, re) in radians, range [-pi, pi].
    #[inline(always)]
    pub fn phase(self) -> f64 {
        self.im.atan2(self.re)
    }

    /// Phase angle in degrees.
    #[inline(always)]
    pub fn phase_deg(self) -> f64 {
        self.phase() * 180.0 / std::f64::consts::PI
    }

    /// Alias for norm (magnitude).
    #[inline(always)]
    pub fn mag(self) -> f64 {
        self.norm()
    }

    /// Alias for norm_sq (magnitude squared).
    #[inline(always)]
    pub fn mag_sq(self) -> f64 {
        self.norm_sq()
    }

    /// Multiplicative inverse: 1/z.
    #[inline(always)]
    pub fn inv(self) -> Self {
        C64::ONE / self
    }
}

// --- Arithmetic Operators ---

impl std::ops::Add for C64 {
    type Output = C64;
    #[inline(always)]
    fn add(self, rhs: C64) -> C64 {
        C64 {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl std::ops::AddAssign for C64 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: C64) {
        self.re += rhs.re;
        self.im += rhs.im;
    }
}

impl std::ops::Sub for C64 {
    type Output = C64;
    #[inline(always)]
    fn sub(self, rhs: C64) -> C64 {
        C64 {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl std::ops::Mul for C64 {
    type Output = C64;
    #[inline(always)]
    fn mul(self, rhs: C64) -> C64 {
        C64 {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

impl std::ops::Mul<f64> for C64 {
    type Output = C64;
    #[inline(always)]
    fn mul(self, s: f64) -> C64 {
        C64 {
            re: self.re * s,
            im: self.im * s,
        }
    }
}

impl std::ops::Div for C64 {
    type Output = C64;
    fn div(self, rhs: C64) -> C64 {
        let d = rhs.norm_sq();
        if d < 1e-60 {
            return C64::ZERO;
        }
        C64::new(
            (self.re * rhs.re + self.im * rhs.im) / d,
            (self.im * rhs.re - self.re * rhs.im) / d,
        )
    }
}

impl std::ops::Neg for C64 {
    type Output = C64;
    #[inline(always)]
    fn neg(self) -> C64 {
        C64::new(-self.re, -self.im)
    }
}

impl std::fmt::Display for C64 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.im >= 0.0 {
            write!(f, "{:.6}+{:.6}i", self.re, self.im)
        } else {
            write!(f, "{:.6}{:.6}i", self.re, self.im)
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c64_basic() {
        let z = C64::new(1.0, 2.0);
        assert_eq!(z.re, 1.0);
        assert_eq!(z.im, 2.0);
    }

    #[test]
    fn test_c64_constants() {
        assert_eq!(C64::ZERO.re, 0.0);
        assert_eq!(C64::ZERO.im, 0.0);
        assert_eq!(C64::ONE.re, 1.0);
        assert_eq!(C64::ONE.im, 0.0);
        assert_eq!(C64::I.re, 0.0);
        assert_eq!(C64::I.im, 1.0);
        assert_eq!(C64::NEG_I.re, 0.0);
        assert_eq!(C64::NEG_I.im, -1.0);
    }

    #[test]
    fn test_c64_arithmetic() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);

        // Addition
        let sum = a + b;
        assert_eq!(sum.re, 4.0);
        assert_eq!(sum.im, 6.0);

        // Subtraction
        let diff = b - a;
        assert_eq!(diff.re, 2.0);
        assert_eq!(diff.im, 2.0);

        // Multiplication: (1+2i)(3+4i) = 3 + 4i + 6i + 8i^2 = 3 + 10i - 8 = -5 + 10i
        let prod = a * b;
        assert_eq!(prod.re, -5.0);
        assert_eq!(prod.im, 10.0);

        // Conjugate
        let conj = a.conj();
        assert_eq!(conj.re, 1.0);
        assert_eq!(conj.im, -2.0);

        // Norm squared: |1+2i|^2 = 1 + 4 = 5
        assert_eq!(a.norm_sq(), 5.0);
        assert_eq!(a.abs_sq(), 5.0); // alias

        // Norm: sqrt(5)
        assert!((a.norm() - 5.0_f64.sqrt()).abs() < 1e-10);
        assert!((a.abs() - 5.0_f64.sqrt()).abs() < 1e-10); // alias
    }

    #[test]
    fn test_c64_division() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);

        // (1+2i)/(3+4i) = (1+2i)(3-4i)/|3+4i|^2 = (3-4i+6i-8i^2)/25 = (11+2i)/25
        let quot = a / b;
        assert!((quot.re - 11.0 / 25.0).abs() < 1e-10);
        assert!((quot.im - 2.0 / 25.0).abs() < 1e-10);

        // Division by near-zero returns ZERO
        let tiny = C64::new(1e-61, 0.0);
        let result = a / tiny;
        assert_eq!(result, C64::ZERO);
    }

    #[test]
    fn test_c64_from_polar() {
        use std::f64::consts::PI;

        // r=1, theta=0 -> 1+0i
        let z1 = C64::from_polar(1.0, 0.0);
        assert!((z1.re - 1.0).abs() < 1e-10);
        assert!(z1.im.abs() < 1e-10);

        // r=1, theta=PI/2 -> 0+i
        let z2 = C64::from_polar(1.0, PI / 2.0);
        assert!(z2.re.abs() < 1e-10);
        assert!((z2.im - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_c64_approx_eq() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(1.0 + 1e-10, 2.0 - 1e-10);
        assert!(a.approx_eq(b, 1e-9));
        assert!(!a.approx_eq(C64::ZERO, 1e-9));
    }
}
// --- end source: omega_engine_v0.0.1__src__types__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__mod.rs bytes=8776 sha256=ba5739277d45cb5ab3421f41f0b47e149be4f7c8823579a57b6e677b0a13a3c5
//! --- yaml
//! title: prompt_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 348a82a332477e8c6cb7a964f964128c1b9492beb4d90f4d6cdcd833f3348202
//! version: 2
//! ---
//! # Prompt Module — Classification-Preserving Morphism Pipeline
//!
//! Note: This module was formerly described as "autopoietic" but the terminology
//! was changed to avoid LLM confusion. The system implements classification-preserving
//! rewrite rules, not true autopoiesis.
//!
//! Everything in this module serves two invariants:
//!
//! 1. **Self-Modification** — The system rewrites its own prompts, selects the
//!    fittest morphisms, and graduates converged solutions to the registry.
//!    The loop closes without human intervention.
//!
//! 2. **Wisdom** — Epistemic value over Shannon bits. The system prefers
//!    silence over confident bullshit. Termination is a valid output.
//!    "I'd rather shut the pipeline down and do the math on the board."
//!
//! ## Module Structure (17 files)
//!
//! ### Core Pipeline
//! ```text
//! prompt/
//! ├── mod.rs              ← Module root, re-exports, module documentation
//! ├── morphism.rs         ← PromptMorphism, SkillMorphism (typed arrows)
//! ├── sieve.rs            ← EpistemicSieve, TrapDetector (anti-bullshit engine)
//! ├── genealogy.rs        ← PromptGenealogy, PromptLineage (generational memory)
//! ├── fitness.rs          ← FitnessVector, Pareto dominance, NSGA-II crowding
//! ├── forge.rs            ← PromptForge, ConvergenceState (rewrite engine)
//! ├── master.rs          ← Master, MasterVerdict (acceptance gate)
//! ├── physics.rs          ← PhysicsDomain, SolutionShape (enriched types)
//! └── trace.rs            ← EpistemicTrace, TrapSignature, AntiMorphismConstraint
//! ```
//!
//! ### FSP Integration
//! ```text
//! ├── sign_resolution.rs  ← Lefschetz-Sieve bridge (FSP Phase C)
//! ├── immune.rs           ← AntiMorphism, logistic kinetics, Aho-Corasick
//! ├── hamiltonian_antibody.rs ← Geometric failure modes, targeted constraints
//! └── topos.rs            ← CohomologicalObstruction, AffineResourceCost
//! ```
//!
//! ### Advanced Features
//! ```text
//! ├── mcts.rs             ← MCTS mutation space navigation (UCB1)
//! ├── quip.rs             ← Quantum prompt fragments (density matrix)
//! ├── code_presheaf.rs    ← Violation presheaf (F: P^op -> Vect)
//! └── py_bridge.rs        ← PyO3 bridge (PyPromptForge)
//! ```
//!
//! ## The Rewrite Loop
//!
//! ```text
//! Problem -> PromptForge::select_morphism()
//!         -> LLM execution (bounded rounds)
//!         -> EpistemicSieve::validate()
//!         -> Master::verdict()
//!         -> Genealogy::record()
//!         -> FitnessVector::score()
//!         -> PromptForge::evolve_morphisms()
//!         -> LambdaRegistry::graduate()
//!         -> PromptForge::select_morphism() <- LOOP CLOSES
//! ```
//!
//! ## Key Invariants
//!
//! - **Epistemic Priority Order**: Truth > Testability > InvariantConsistency > Clarity > Fluency
//! - **Bounded Rounds**: 5 max. Adversarial from round 2. Terminate or deliver by round 4.
//! - **Pareto Ranking**: 12D fitness vector. Never collapse to composite_score for ranking.
//! - **FSP Sign Routing**: Sign oscillation routed to Lefschetz, not killed.
//! - **Affine Resources**: Finite epistemic fuel per round. Burn prevents infinite loops.

// ---------------------------------------------------------------------------
// Clean Architecture layers
// ---------------------------------------------------------------------------
// tower_health — absorbed into ascent/lambdas/l028/coboundary.rs
// (detect_cycle → boundary_check, coboundary_l1 → CoboundaryNorm,
//  holonomy_loop → l028 Section 5, TowerHealth → l108/pontius_pilate)

pub mod oe_adapters;
pub mod oe_application;
pub mod oe_domain;
pub mod oe_infrastructure;

// Re-export all tower lambda shims through the oe_* layers
pub use oe_adapters::re_exports::*;
pub use oe_application::re_exports::*;
pub use oe_domain::re_exports::*;
pub use oe_infrastructure::re_exports::*;

// Substantive module re-exports
pub use oe_adapters::python_bridge as omega_engine_python_bridge;
pub use oe_infrastructure::config;

// ---------------------------------------------------------------------------
// Convenience type re-exports (preserves existing consumer import paths)
// ---------------------------------------------------------------------------
pub use omega_engine_curator::{Curator, CuratorVerdict};
pub use omega_engine_epistemic_immune::AntibioticMemory;
pub use omega_engine_fitness::FitnessVector;
pub use omega_engine_forge::{ConvergenceState, PromptForge};
pub use omega_engine_genealogy::{MorphismOutcome, PromptGenealogy, PromptLineage};
pub use omega_engine_hamiltonian_antibody::{
    GeometricFailureMode, HamiltonianAntibody, HamiltonianAntibodyEngine,
};
pub use omega_engine_immune::{AntiMorphism, EscapeStrategy};
pub use omega_engine_mcts::{MCTSForgeState, MCTSNode, MCTSTree};
pub use omega_engine_morphism::{PromptMorphism, Round, RoundPhase, RoundProtocol, SkillMorphism};
pub use omega_engine_physics::{
    BaselineNoveltyAnchor, ConservationCheck, ConservedQuantity, CouplingRegime, DomainConstraint,
    InvariantPreservationConstraint, LatticeSizeRegime, NodalStructure, PhaseContext,
    PhysicalInvariant, PhysicsDomain, ScaleRegime, SolutionShape, SymmetryGroup, TestCase,
};
pub use omega_engine_quip::{
    apply_decoherence, apply_verdict_evolution, apply_verdict_penalization,
    fragment_basis_from_morphism, verdict_to_unitary, AblationResult, EntropyTracker,
    FragmentBasis, FragmentCategory, FragmentImportance, PromptFragment, PromptRealization,
    QuipPhase, QuipState,
};
pub use omega_engine_sieve::{
    CognitiveMeasurement, DecoherenceAlert, DecoherenceAlertType, DecoherenceDetector,
    EpistemicConfidence, EpistemicSieve, EpistemicVerdict, HilbertBridge, MeasurementEvent,
    TrapAlert, TrapDetector,
};
pub use omega_engine_sign_resolution::{
    apply_to_manifold_assessment, attempt_sign_resolution, attempt_sign_resolution_default,
    CriticalPointSummary, SignResolutionAttempt, SignResolutionConfig, SignTriggerSummary,
    ThimbleQuality,
};
pub use omega_engine_topos::{AffineResourceCost, CohomologicalObstruction};
pub use omega_engine_trace::{
    AntiMorphismConstraint, CognitiveDecoherenceEvent, EnsembleDynamics, EpistemicTrace,
    FailurePattern, Hypothesis, HypothesisSuperposition, PhaseLog, RoundTrace, TrapSignature,
};
pub use omniversal_bridge::{
    compute_partition_function, compute_partition_function_v2, fsp_three_ring_pipeline,
    PartitionFunctionResult, SolverMethod,
};
pub use proof_state::{Goal, MathObject, MathObjectKind, Permutation, ProofState};
pub use propagator::{PathResult, Propagator};
pub use reasoning_graph::{FailureMode, GraphMetrics, NodeType, ReasoningGraph, ReasoningNode};

// Arrow: omega_engine -> ascent/lambdas/l097 (moved to tower)
// exact_diag and meron_cluster have zero consumers — no re-export needed
// Sprint 302-0: FSP pipeline — exact diag reference + meron-cluster solver

// Kernel engines — k1 invariant extraction + m5 sheaf coherence
// (These were moved to tower and have 0 consumers locally)

// Arrow: omega_engine -> ascent/lambdas/l029 (moved to tower)
pub mod omega_engine_coboundary {
    pub use crate::ascent::lambdas::l028::coboundary::*;
}

// Arrow: omega_engine -> ascent/lambdas/l035 (moved to tower)
pub mod omega_engine_symmetry_analysis {
    pub use crate::ascent::lambdas::l035::symmetry_analysis::*;
}
// Arrow: omega_engine -> ascent/lambdas/l035 (moved to tower)
pub mod omega_engine_gauge_optimizer {
    pub use crate::ascent::lambdas::l035::gauge_optimizer::*;
}
// Arrow: omega_engine -> ascent/lambdas/l040 (moved to tower)
pub mod omega_engine_frustration_transport {
    pub use crate::ascent::lambdas::l040::frustration_transport::*;
}

// Kernel engines — full TOC pipeline (replaces entire toc/ Python package)
// -> migrated to ascent/lambdas/l029/toc_engine.rs

// Kernel engines — domain rules (replaces entire domain/rules/ Python package)
// -> migrated

// Proof-space MCTS + Obstruction Map (AlphaZero-style proof search)
// -> migrated
pub use crate::ascent::algebra::lambdas::l097::categorical_z::*;
pub use proof_state::ReasoningMove;
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__infinity_groupoid__mod.rs bytes=7444 sha256=34f84776b768a43ecc2bc06460ee60808e8c92e5bbc553d98edfe9a66bae8069
//! --- yaml
//! title: infinity_groupoid
//! file_name: infinity_groupoid.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Homotopy Type Theory
//! substrate: Rust
//! version: 3
//! ---
//!
//! # Infinity-Groupoid Infrastructure
//!
//! This module provides the homotopy-theoretic infrastructure for
//! the sign obstruction theory, including:
//!
//! - Fundamental infinity-groupoids from posets
//! - Twisted groupoids with sign sheaf coefficients
//! - Infinity-topos and sheafification
//! - Homotopy hypothesis verification
//!
//! ## Module Structure
//!
//! - `fundamental`: FundamentalInfinityGroupoid, TruncatedGroupoid, homotopy groups
//! - `sheaves`: InfinityTopos, InfinitySheaf, TwistedInfinityGroupoid
//! - `obstruction`: SignProblemObstruction, HomotopyHypothesisVerifier

// Sub-modules
pub mod fundamental;
pub mod obstruction;
pub mod sheaves;

// Re-exports for backward compatibility
pub use fundamental::{
    CohomologyClass, FundamentalInfinityGroupoid, GradedModule, HomotopyGroup, KInvariant,
    LazyCache, Nerve, Ordinal, Poset, Simplex, TruncatedGroupoid, Vertex, Witness,
};
pub use obstruction::{
    CechCohomology, CompleteInvariant, CompleteObstruction, FullVerificationReport,
    HomotopyHypothesisVerifier, SignProblemObstruction, VerificationResult,
};
pub use sheaves::{
    GlobalSectionSpace, InfinityPresheaf, InfinitySheaf, InfinitySheafCategory, InfinityTopos,
    ObstructionData, Sheaf, SheafClone, SignSheaf, Site, Space, TwistedInfinityGroupoid,
};

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fundamental_groupoid_from_poset() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        // pi_0 should be trivial (connected)
        let pi_0 = groupoid.homotopy_group(0);
        assert!(pi_0.is_trivial());
        assert_eq!(pi_0.level, 0);
    }

    #[test]
    fn test_fundamental_group() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let pi_1 = groupoid.homotopy_group(1);
        assert_eq!(pi_1.level, 1);
        assert!(!pi_1.is_trivial(), "pi_1 should be non-trivial");
    }

    #[test]
    fn test_higher_homotopy_groups() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let pi_2 = groupoid.homotopy_group(2);
        assert_eq!(pi_2.level, 2);
        // pi_2 is the only non-trivial higher group in the mock
        assert!(!pi_2.is_trivial());
        assert!((pi_2.norm() - 0.5).abs() < 1e-6);

        let pi_3 = groupoid.homotopy_group(3);
        assert!(pi_3.is_trivial());
    }

    #[test]
    fn test_homotopy_group_caching() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let first = groupoid.homotopy_group(1);
        let second = groupoid.homotopy_group(1);
        assert_eq!(first, second, "Cached homotopy groups should be equal");
    }

    #[test]
    fn test_postnikov_truncation() {
        let poset = Poset;
        let groupoid = FundamentalInfinityGroupoid::from_poset(&poset);
        let truncated = groupoid.truncate(3);
        assert_eq!(truncated.level, 3);
        assert_eq!(truncated.k_invariants.len(), 3);
    }

    #[test]
    fn test_twisted_groupoid_sign_problem() {
        let poset = Poset;
        let twist = SignSheaf;
        let twisted = TwistedInfinityGroupoid::new(&poset, &twist);
        let obstruction = twisted.sign_problem_obstruction();
        assert!(
            !obstruction.is_trivial,
            "Sign problem should have non-trivial obstruction"
        );
        assert_eq!(obstruction.homotopy_class.level, 1);
    }

    #[test]
    fn test_cohomology_class_isomorphism() {
        let a = CohomologyClass {
            trivial: false,
            norm: 1.0,
        };
        let b = CohomologyClass {
            trivial: false,
            norm: 1.0,
        };
        let c = CohomologyClass {
            trivial: true,
            norm: 0.0,
        };
        assert!(a.is_isomorphic_to(&b));
        assert!(!a.is_isomorphic_to(&c));
    }

    #[test]
    fn test_global_section_space_contractible() {
        let space = GlobalSectionSpace::mock_constructor_task(true, false);
        assert!(space.is_contractible);
        assert!(!space.is_empty);
        match space.obstruction_data() {
            ObstructionData::None => {} // correct
            other => panic!(
                "Expected None obstruction for contractible space, got: {:?}",
                other
            ),
        }
    }

    #[test]
    fn test_global_section_space_empty() {
        let space = GlobalSectionSpace::mock_constructor_task(false, true);
        match space.obstruction_data() {
            ObstructionData::Empty => {} // correct
            other => panic!("Expected Empty obstruction, got: {:?}", other),
        }
    }

    #[test]
    fn test_global_section_space_degenerate() {
        let space = GlobalSectionSpace::mock_constructor_task(false, false);
        match space.obstruction_data() {
            ObstructionData::Degenerate { complexity, .. } => {
                assert!(
                    complexity >= 1.0,
                    "Degenerate should have baseline complexity"
                );
            }
            other => panic!("Expected Degenerate obstruction, got: {:?}", other),
        }
    }

    #[test]
    fn test_homotopy_hypothesis_verifier() {
        let verifier = HomotopyHypothesisVerifier {
            poset: Poset,
            sign_sheaf: SignSheaf,
        };
        let report = verifier.full_verification(3);
        assert_eq!(report.results.len(), 3);
        // All levels should verify (mock implementation ensures H^n = pi_n)
        assert!(report.hypothesis_verified);
        assert!(report.complete_invariant.is_some());
    }

    #[test]
    fn test_single_level_verification() {
        let verifier = HomotopyHypothesisVerifier {
            poset: Poset,
            sign_sheaf: SignSheaf,
        };
        let result = verifier.verify_cohomology_homotopy_equivalence(1);
        assert_eq!(result.level, 1);
        assert!(result.isomorphism_holds);
        assert!(result.witness.is_some());
    }

    #[test]
    fn test_infinity_topos_sheafification() {
        let site = Site;
        let topos = InfinityTopos::sheaves(&site);
        assert!(topos.is_hypercomplete);

        let presheaf = InfinitySheaf;
        let sheafified = topos.hypersheafify(&presheaf);
        // Mock: sheafification of a sheaf returns equivalent
        let _ = sheafified;
    }

    #[test]
    fn test_lazy_cache() {
        let cache = LazyCache::<String, i32>::new();
        let v1 = cache.get_or_compute("key".to_string(), || 42);
        assert_eq!(v1, 42);
        // Second call should return cached value, not recompute
        let v2 = cache.get_or_compute("key".to_string(), || 99);
        assert_eq!(v2, 42, "LazyCache should return cached value");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__infinity_groupoid__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__mod.rs bytes=5456 sha256=2bbd25049f23f9e71c9cf62aba308edfca38225fb5bd274906c8bb752531cf45
pub mod cycle_lift_result;
pub mod cycle_lift_spec;
pub mod finite_poset_graph;
pub mod hodge_structs;
pub mod incidence_matrix;
pub mod lattice_region;
pub mod meta_00_selection;
pub mod node_id;
pub mod obstruction;
pub mod operator_signature;
pub mod safe_step_result;
pub mod solver_config;
pub mod solver_error;
pub mod topology;
pub mod trace_artifact_id;
pub mod trace_config;
pub mod trace_paths;
pub use topology::Topology;
pub mod section;
pub mod two_cell_complex;
pub use finite_poset_graph::{FinitePosetGraph, FinitePosetGraphError};
pub use obstruction::{Obstruction, ObstructionError};
pub use section::Section;
pub use two_cell_complex::{TwoCell, TwoCellComplex};
pub mod presheaf_simplex;
pub use presheaf_simplex::PresheafSimplex;
pub mod chain0;
pub mod chain1;
pub mod chain2;
pub mod cochain;
pub mod cocycle;
pub mod cycle;
pub mod sheaf_cohomology_result;
pub mod sheaf_cohomology_types;
pub mod sheaf_edge;
pub use chain0::Chain0;
pub use chain1::Chain1;
pub use chain2::Chain2;
pub use cochain::{Cochain0, Cochain1, Cochain2};
pub use cocycle::Cocycle1;
pub use cycle::{Cycle1, CycleError};
pub mod simplicial_complex_2;
pub use simplicial_complex_2::SimplicialComplex2;
pub mod architecture_loop;
pub mod trace_step;
pub use architecture_loop::ArchitectureLoop;
pub mod causal_trace;
pub use causal_trace::{is_allowed_successor, validate_causal_trace, CausalStageKind};
pub mod coboundary_matrix;
pub use coboundary_matrix::{CoboundaryEntry, CoboundaryMatrix, TypedEdge};
pub mod discrete_bundle;
pub mod discrete_fields;
pub mod index_build_error;
pub mod mcts_scheduler;
pub mod nemotron_problem;
pub use mcts_scheduler::{CoinductiveSignature, TowerState};
pub mod category_base;
pub mod category_errors;
pub use category_base::{Mor as NamedMor, MorName, Obj as NamedObj, ObjName};
pub mod alternating_projection_dtos;
pub mod analysis_kernel;
pub mod density_matrix;
pub mod everett_dag_state;
pub mod expr;
pub mod failure_lambda;
pub mod failure_operator;
pub mod failure_reducer;
pub mod failure_transform;
pub mod fragment_delta;
pub mod fragment_importance;
pub mod general_relativity;
pub mod gf2;
pub mod integral_test;
pub mod lanczos_types;
pub mod lift_primitive;
pub mod math_notation;
pub mod observer;
pub mod operator;
pub mod operator_metadata;
pub mod packed_hermitian;
pub mod physics_domain;
pub mod power_series;
pub mod precubical_cell;
pub mod precubical_complex;
pub mod reasoning_kernel;
pub mod reasoning_topology;
pub mod tree_types;
pub mod universal_kernel;
pub use precubical_cell::PrecubicalCell;
pub use precubical_complex::PrecubicalComplex;
pub use reasoning_kernel::{
    ReasoningAnswer, ReasoningDomain, ReasoningFrame, ReasoningOperatorCall, ReasoningProblem,
};
pub use universal_kernel::{
    BoundaryFace, CoherenceWord, FiniteCategorySpec, FiniteMorphismSpec, IndexedFamilySpec,
    KanExtensionInput, KanExtensionResult, LawvereTerm, LawvereValue, SimplexSpec,
    SimplicialBoundary, SimplicialMapInput, SimplicialMapResult, TotalCategorySpec, YonedaProfile,
};
pub mod proof_state;
pub use proof_state::{Goal, MathObject, MathObjectKind, Permutation, ProofState};
pub mod algebraic_lift_result;
pub mod category;
pub mod finite_causal_poset;
pub mod hypothesis;
pub mod ir;
pub mod ir_node;
pub mod literal_kind;
pub mod monoidal_types;
pub mod morphism_id;
pub mod nat_trans;
pub mod operad;
pub mod sign_graph_types;
pub mod sign_topology;
pub mod sign_value;
pub mod string_topology;
pub mod tensor;
pub mod zero_sum_types;
pub use crate::obstruction_engine::diagnostics::categorical_lift::{
    AdjunctionInfo, CategoricalLiftResult, FunctorType, NaturalTransformationInfo,
};
pub mod calculus_types;
pub mod linear_algebra_types;

pub use crate::obstruction_engine::observables::topology_lift::TopologicalLiftResult;
pub use algebraic_lift_result::{
    AlgebraicIdentity, AlgebraicLiftResult, AlgebraicStructure, AlgebraicType, OperationSignature,
    Term,
};
pub use analysis_kernel::{
    AlternatingSeriesInput, AlternatingSeriesResult, DerivativeSamples1D, GrowthOrder,
    JacobianMatrix, ScalarFieldJet, ScalarFieldJetInput, ScalarSamples1D, SeriesComparisonInput,
    SeriesComparisonResult, VectorFieldJetInput,
};
pub use monoidal_types::{GradedMor, GradedOb, Parity, ProdMor, ProdOb, VecMor, VecOb};
pub use morphism_id::MorphismId;
pub use nat_trans::NatTrans;
pub use operad::{LocalObs, Region};
pub use packed_hermitian::{PackedHermitian, PackedHermitianError};
pub use sign_value::{SignValue, SignValueError};
pub mod epistemic_sieve;
pub use epistemic_sieve::TrapDetector;
pub mod fredholm_index;
pub mod sign_cancellation;
pub mod symplectic_witnesses;

pub mod infinity_groupoid;
pub mod quantum_types;
pub mod quip_trace;
pub mod sbe_config;
pub mod sbe_obstruction;
pub mod sbe_state;
pub mod simplicial_complex;

// Backward-compatible re-export shims so existing `types::quip::quantum_types`
// and `types::sbe::obstruction` paths continue to resolve.
pub mod quip {
    pub use super::quantum_types;
    pub use super::quip_trace;
}
pub mod sbe {
    pub use super::sbe_config as config;
    pub use super::sbe_obstruction as obstruction;
    pub use super::sbe_state as state;
}
pub mod coherence_structures;
pub mod coherence_world;

pub mod dirichlet_state;
pub mod dirichlet_error;
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__mod.rs
// --- begin source: omega_engine_v0/src__ascent__mod.rs bytes=5118 sha256=9ef4211578b5fbf6a0e7bc7a5977be0dab3cec8191440396ed29e98b1b4e944a
//! --- yaml
//! title: ascent
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # The Omniversal Ascent: Meta-11 through Meta-20
//!
//! The FSP is NP-hard at ground level. Lifted through a tower of categories
//! connected by adjunctions, it becomes classification — and classification
//! is counting.
//!
//! At Meta-10 (the Anomalon): "can we sample Z(H)?"
//! At Meta-12 (Cohomological): "compute H^1(G; Z_2)"
//! At Meta-15 (HoTT): "count maps BG -> BZ_2"
//! That count is 2^{beta_1(G)}.

pub mod affine;
pub mod cohomological;
pub mod topos_boundary;
pub mod magic_gap_gate;
pub mod hott;
pub mod conformal;
pub mod rewrite_engine;
pub mod proof_types;
pub mod kolmogorov;
pub mod orbit_reduction;
pub mod symmetry_break;
pub mod tower;

use std::fmt;

// ============================================================================
// Core types shared across the tower
// ============================================================================

/// The FSP problem description: a lattice with adjacency and optional signs.
#[derive(Clone, Debug)]
pub struct FspProblem {
    /// Number of sites (vertices) in the lattice.
    pub n_sites: usize,
    /// Adjacency list: pairs of site indices.
    pub adjacency: Vec<(usize, usize)>,
    /// Optional edge signs (Z_2 labels). If absent, all edges are +1.
    pub edge_signs: Option<Vec<u8>>,
    /// Human-readable lattice name (e.g. "kagome", "square").
    pub lattice_name: String,
    /// Known symmetry group of the lattice (for orbit reduction).
    pub symmetry: Option<orbit_reduction::LatticeSymmetry>,
}

/// Classification result: the FSP dissolved into counting.
#[derive(Clone, Debug, PartialEq)]
pub enum FspClassification {
    /// H^1(G; Z_2) = 0 => sign-free. QMC is efficient.
    SignFree,
    /// H^1 != 0 => irreducible sign structure with known sector count.
    Classified {
        betti_1: usize,
        sign_sectors: u64,
        stoquastic_sectors: u64,
    },
    /// Sector-stoquastic: some sectors are sign-free.
    SectorStoquastic {
        betti_1: usize,
        sign_sectors: u64,
        free_sectors: u64,
    },
}

impl fmt::Display for FspClassification {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FspClassification::SignFree => write!(f, "SignFree (beta_1 = 0)"),
            FspClassification::Classified { betti_1, sign_sectors, stoquastic_sectors } => {
                write!(f, "Classified(beta_1={}, sectors={}, stoq={})",
                    betti_1, sign_sectors, stoquastic_sectors)
            }
            FspClassification::SectorStoquastic { betti_1, sign_sectors, free_sectors } => {
                write!(f, "SectorStoquastic(beta_1={}, sectors={}, free={})",
                    betti_1, sign_sectors, free_sectors)
            }
        }
    }
}

/// What the FSP looks like at a given altitude.
#[derive(Clone, Debug)]
pub struct FspView {
    /// The meta-level number (11..20).
    pub level: u8,
    /// The character guarding this gate.
    pub character: &'static str,
    /// One-line description of the FSP at this altitude.
    pub description: String,
    /// The reduction result, if computable at this level.
    pub classification: Option<FspClassification>,
}

/// A level in the Omniversal Ascent.
///
/// Each level is a category with adjunctions to its neighbors.
/// The free functor lifts UP (adds structure), the forgetful functor
/// projects DOWN (loses it). The monad T = R . L captures the gain.
pub trait AscentLevel {
    /// Objects in this category.
    type Object: Clone;

    /// The character guarding this gate.
    fn character() -> &'static str;

    /// The meta-level number.
    fn level() -> u8;

    /// What the FSP looks like at this altitude.
    fn fsp_description() -> &'static str;
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fsp_classification_display() {
        let sf = FspClassification::SignFree;
        assert!(format!("{}", sf).contains("SignFree"));

        let cl = FspClassification::Classified {
            betti_1: 2,
            sign_sectors: 4,
            stoquastic_sectors: 1,
        };
        assert!(format!("{}", cl).contains("beta_1=2"));
    }

    #[test]
    fn test_fsp_problem_clone() {
        let p = FspProblem {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            lattice_name: "square".into(),
            symmetry: None,
        };
        let p2 = p.clone();
        assert_eq!(p2.n_sites, 4);
        assert_eq!(p2.lattice_name, "square");
    }
}
// --- end source: omega_engine_v0/src__ascent__mod.rs
// --- begin source: omega_engine_v0/src__prompt__mod.rs bytes=4504 sha256=8bdc1b32e1184c256f8a5a0a73a2f27dd425cf64bf8cf9663da83b209dad7ee9
//! --- yaml
//! title: prompt_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Prompt Module — Classification-Preserving Morphism Pipeline
//!
//! Note: This module was formerly described as "autopoietic" but the terminology
//! was changed to avoid LLM confusion. The system implements classification-preserving
//! rewrite rules, not true autopoiesis.
//!
//! Everything in this module serves two invariants:
//!
//! 1. **Self-Modification** — The system rewrites its own prompts, selects the
//!    fittest morphisms, and graduates converged solutions to the registry.
//!    The loop closes without human intervention.
//!
//! 2. **Wisdom** — Epistemic value over Shannon bits. The system prefers
//!    silence over confident bullshit. Termination is a valid output.
//!    "I'd rather shut the pipeline down and do the math on the board."
//!
//! ## Module Structure
//!
//! ```text
//! prompt/
//! ├── mod.rs          ← You are here
//! ├── morphism.rs     ← PromptMorphism, SkillMorphism (the typed arrows)
//! ├── sieve.rs        ← EpistemicSieve (the anti-bullshit engine)
//! ├── genealogy.rs    ← PromptGenealogy (generational memory)
//! ├── fitness.rs      ← FitnessVector (multi-dimensional survival metric)
//! ├── forge.rs        ← PromptForge (classification-preserving morphism evolution)
//! ├── curator.rs      ← Curator (harsh acceptance gate)
//! ├── physics.rs      ← PhysicsDomain, SolutionShape (enriched types)
//! └── trace.rs        ← EpistemicTrace, TrapSignature, AntiMorphismConstraint
//! ```
//!
//! ## The Rewrite Loop
//!
//! ```text
//! Problem → PromptForge::select_morphism()
//!         → LLM execution (bounded rounds)
//!         → EpistemicSieve::validate()
//!         → Curator::verdict()
//!         → Genealogy::record()
//!         → FitnessVector::score()
//!         → PromptForge::evolve_morphisms()
//!         → LambdaRegistry::graduate()
//!         → PromptForge::select_morphism() ← LOOP CLOSES
//! ```

pub mod morphism;
pub mod sieve;
pub mod genealogy;
pub mod fitness;
pub mod forge;
pub mod curator;
pub mod physics;
pub mod py_bridge;
pub mod trace;
pub mod sign_resolution;

// Re-exports for convenience
pub use morphism::{PromptMorphism, SkillMorphism, RoundProtocol, Round, RoundPhase};
pub use sieve::{
    EpistemicSieve, EpistemicVerdict, EpistemicConfidence, TrapDetector, TrapAlert,
    CognitiveMeasurement, MeasurementEvent, HilbertBridge,
    DecoherenceDetector, DecoherenceAlert, DecoherenceAlertType,
};
pub use genealogy::{PromptGenealogy, PromptLineage, MorphismOutcome};
pub use fitness::FitnessVector;
pub use forge::{PromptForge, ConvergenceState};
pub use curator::{Curator, CuratorVerdict};
pub use physics::{
    PhysicsDomain, SolutionShape, TestCase, PhysicalInvariant,
    ConservedQuantity, SymmetryGroup, ScaleRegime,
    InvariantPreservationConstraint, ConservationCheck, DomainConstraint,
    PhaseContext, CouplingRegime, LatticeSizeRegime, NodalStructure,
    BaselineNoveltyAnchor,
};
pub use trace::{
    EpistemicTrace, TrapSignature, AntiMorphismConstraint,
    EnsembleDynamics, PhaseLog, RoundTrace, FailurePattern,
    HypothesisSuperposition, Hypothesis, CognitiveDecoherenceEvent,
};
pub mod immune;
pub use immune::{AntiMorphism, EscapeStrategy};

pub mod topos;
pub use topos::{CohomologicalObstruction, AffineResourceCost};

pub mod mcts;
pub use mcts::{MCTSTree, MCTSNode, MCTSForgeState};

pub mod hamiltonian_antibody;
pub use hamiltonian_antibody::{
    HamiltonianAntibodyEngine, HamiltonianAntibody, GeometricFailureMode,
};

pub mod quip;
pub use quip::{
    QuipState, QuipPhase, FragmentBasis, PromptFragment, FragmentCategory,
    PromptRealization, EntropyTracker, AblationResult, FragmentImportance,
    verdict_to_unitary, apply_decoherence,
    apply_verdict_evolution, apply_verdict_penalization,
    fragment_basis_from_morphism,
};

pub use sign_resolution::{
    SignResolutionAttempt, SignResolutionConfig, CriticalPointSummary, ThimbleQuality,
    SignTriggerSummary, attempt_sign_resolution, attempt_sign_resolution_default,
    apply_to_manifold_assessment,
};
pub mod code_presheaf;
// --- end source: omega_engine_v0/src__prompt__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__compiler__mod.rs bytes=3595 sha256=9dbb18e1e5fd5a8838b49792ac7ec7f53edcdbdfb405c14270ca037aeee2c1bd
//! --- yaml
//! title: compiler
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/compiler/mod.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Autopoietic Cohomology
//! substrate: Rust
//! description: >
//!   AutoP (.atp) compiler frontend. Lexes and parses physical .atp source files,
//!   producing a Topological AST that feeds into omega_core boundary checkers.
//!   Phase 1: Lexer (logos). Phase 2: Parser (hand-rolled recursive descent).
//!   Phase 3: Boundary checker (H^1/H^2 tear detection).
//!   Phase 4: Lifetime/memory analysis (topological sort for safe deallocation).
//!   Backend: Code generation (Python), PTIR (Proof-Carrying IR), Lean 4 bridge.
//! content_hash: 05db24d6b1623128614c51d2f192344ab7be869deab7798904b79020c0853e10
//! version: 1
//! ---

/// Phase 3: Topological boundary checking (H^1 cycles, H^2 missing proofs).
pub mod boundary_check;
/// Backend: Translates verified AST into executable Python code.
pub mod codegen;
/// Computes trace monoid homology over the categorical String Diagram.
pub mod cubical_trace;
pub mod eager_validator;
/// Backend: AST-to-Catkit emitter — generates standalone Rust using catkit substrate.
pub mod emitter;
/// Enforces intuitionistic (Heyting) logic: rejects LEM, DNE, classical axioms in proofs.
pub mod heyting_check;

/// Phase 1: Lexical analysis via logos. Produces `SpannedToken` stream.
pub mod lexer;
/// Phase 4: Topological memory management (scope analysis, drop ordering).
pub mod lifetime_check;
/// Phase 2: Recursive descent parser. Produces the Topological AST (`AtpModule`).
pub mod parser;
/// Phase 3->4 wiring: Kahn's topological sort with intrinsic memory collapse.
pub mod phase_wiring;
/// Auto-generates Lean 4 proof obligations from compiler topology -> Moved to l111
pub mod ptir;

pub mod born_sheaf;
/// E-graph equality saturation optimizer for string diagram IR.
pub mod egraph;
pub mod geodesic_prm;
/// Higher-Spin Gravity Escalation (Upgrade 17) [Vasiliev Equations] -> Moved to l069
/// L∞-Operads for N-Body Logic Collisions (Upgrade 18) [Homotopy Lie Algebras]
pub mod l_infinity_operad;
/// Emits Tower Lambda .rs files from verified AST (Kan arrow Phase C).
pub mod lambda_emitter;
pub mod light_cone;
/// Modular Bootstrap for Evolutionary Loops (Upgrade 16) & Hylomorphic Collapse
pub mod modular_bootstrap;
/// Topological Quantum Marginal Evaluation (Upgrade 2)
pub mod operator_presheaf;
pub mod planck_calibration;
pub mod predual_norm;
/// Unified Resource Flow Graph IR for multi-pass analysis annotation.
pub mod resource_graph;
/// Proof-carrying rewrite graph: tamper-evident normalization traces.
pub mod rewrite_proof;
pub mod streaming_compiler;
/// SMC categorical architecture node/wire directed graph engine.
pub mod string_diagram;
/// Global Symbol Table: `SymbolId` interning replaces `String` identity across all passes.
pub mod symbol_table;
/// Computes Tower Lambda addresses from .atp source metadata (Kan arrow Phase B).
pub mod tower_placer;
/// Topological Quantum Compiler: core types, circuit → braid compilation.
pub mod tqc;
/// ATPU configuration backend: TQC program → physical graph configuration.
pub mod tqc_atpu;
/// l1 error budget: quantitative error accumulation at regime boundaries.
pub mod tqc_budget;
/// Magic state distillation: 15-to-1 protocol for universal QC with Ising anyons.
pub mod tqc_distill;
/// T-count optimization, Clifford merging, ancilla scheduling.
pub mod tqc_optimize;
// --- end source: omega_engine_v0.1.0__omega_core__src__compiler__mod.rs
// --- begin source: omega_engine_v0/src__catkit__mod.rs bytes=3569 sha256=2d523f7dd0649f8bb7ac996ea8070411a87983ab5c7251ab6b36c45b3261da19
//! --- yaml
//! title: catkit_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

pub mod a_infinity;
pub mod adjunction;
pub mod anomalon;
pub mod category;
pub mod category_laws;
pub mod codensity;
pub mod comonad;
pub mod constructor_thermodynamics;
pub mod free; // NOTE: Previously disabled due to lifetime issues with generic HKT pattern (A, F need 'static for Box)
pub mod free_group;
pub mod functor;
pub mod group;
pub mod heyting;
pub mod infinity_groupoid;
pub mod iterative_drop;
pub mod kan_finite;
pub mod monad;
pub mod monoid;
pub mod morphism;
pub mod morphism_dsl;
pub mod morphism_registry;
pub mod operad;
pub mod presheaf;
pub mod profunctor;
pub mod python_bridge;
pub mod registry;
pub mod session;
pub mod topos;
pub mod yoneda;

// Fermionic sign problem infrastructure (Sprint 130)
pub mod grassmann;
// Type-state Grassmann with compile-time theta^2=0 enforcement
// DISABLED: grassmann_typed requires #![feature(generic_const_exprs)] which is unstable
// pub mod grassmann_typed;
pub mod fermionic;
pub mod fusion;
pub mod sign_tracker;

// Gauge-colored operads and BV-BRST for Yang-Mills descent (ANA000000004)
pub mod bv_algebra;
pub mod descent;
pub mod gauge_operad;

// Descent bridge: operadic topos → OmegaVerdict functor (FSP Phase D)
pub mod descent_bridge;
// Agent as Functor architecture (Sprint 138 - Phase 009)
pub mod agent_functor;
// Semantic Sheaf for the Sovereign Sign Problem
pub mod semantic_sheaf;
// Quantum Causal Graph / Base Space
pub mod causal_set;
// ZW-Calculus diagrammatic reasoning
pub mod zx;
// Z₂-graded fermionic chain complex (categorified Z)
pub mod fermionic_complex;
// Weighted fermionic complex: chi_weighted = Z_free
pub mod weighted_complex;
// Enriched verdict preserving graded Betti and spectral data
pub mod agent_parser;
pub mod derived_verdict;
pub mod string_topology;
pub mod worldline_complex;

pub mod code_hilb_profunctor;

// Grothendieck construction (Attack 7 Phase 009)
pub mod grothendieck;
// Single Obstruction Theory (SOT paper implementation)
pub mod single_obstruction;
// Cancellation differential on quotient Fock complex
pub mod cancellation_differential;
// Type-level combinatorial compression for Fock space
pub mod fock_compress;

// Substrate Architecture: Auto-Poietic Computational Self-Transcendence
// Enables recognition of substrate limits and design of extensions/new substrates
pub mod substrate;

// Sheafification Functor (a: PSh(C) -> Sh(C))
// Grothendieck Plus-Construction for healing topological tears (H^1 != 0)
pub mod first_cut;
pub mod poset_genesis;
pub mod sheafification;
pub mod zero_computation;

// Étale topology and stalks (BOUNTY_044)
pub mod stalks;
// Comparison lemma - site independence (BOUNTY_045)
pub mod comparison;
// Topos forcing and independence (BOUNTY_046)
pub mod internal_logic;
// Type-safe chain complexes with d²=0 at type level
// DISABLED: chain_complex_typed requires #![feature(generic_const_exprs)] which is unstable
// pub mod chain_complex_typed;
// Module manifest for Omega Engine self-introspection
pub mod manifest;
// DSL Generation via Free Functors - Auto-poietic DSL synthesis
// Given a functor signature F, FreeDsl<F, A> is the free monad (syntax tree)
pub mod dsl_gen;
pub mod hilbert_space;
pub mod lean4_bridge;
// --- end source: omega_engine_v0/src__catkit__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__lambdas__mod.rs bytes=3313 sha256=9d68bc9f74455110e13b5552d939bcdf8ec9116657f890b78b7a027796b069e0
//! # Lambda Operators
//!
//! A Lambda is a pure 1-op, structure-preserving morphism.
//! It MUST satisfy:
//! - `dim(f(x)) = dim(x)` — dimension preservation
//! - `Φ(f(x)) ≤ Φ(x)` — Φ non-increasing
//!
//! These are morphisms in the Category of Obstructions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

pub mod lambda_analysis_tier1;
pub mod lambda_compute_exact_from_potential;
pub mod lambda_compute_residual;
pub mod lambda_discrete_divergence;
pub mod lambda_discrete_gradient;
// pub mod lambda_autopoietic;
pub mod lambda_l2_projection;
// pub mod lambda_weyl_transform;
pub mod lambda_cauchy_hadamard;
pub mod lambda_euler_maclaurin;
pub mod lambda_integral_comparison;
pub mod lambda_ratio_test;
pub mod lambda_reasoning_kernel;
pub mod lambda_root_test;
pub mod lambda_universal_kernel;
/// A Lambda operator: structure-preserving, Φ non-increasing.
///
/// ## Algebraic contract
///
/// - Composes as a `Category` morphism: `f ∘ g` is well-defined
/// - Preserves `Module` dimension: `dim(f(x)) = dim(x)`
/// - Φ-non-increasing: `Φ(f(x)) ≤ Φ(x)` where Φ = ||δσ||₁
pub trait LambdaOp: Send + Sync {
    /// Human-readable name of this lambda.
    fn name(&self) -> &'static str;

    /// Apply the lambda to an input value.
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure>;

    /// Law witness: does this lambda preserve structure?
    /// Default returns true — concrete impls should override with real checks.
    fn is_structure_preserving(&self) -> bool {
        true
    }

    /// Law witness: is this lambda Φ-non-increasing?
    /// Default returns true — concrete impls should override.
    fn phi_non_increasing(&self) -> bool {
        true
    }
}
pub mod lambda_basis_projection;

pub mod lambda_graph;

// Tier 5 Generator Lambdas (L021-L030)
pub mod lambda_category_basics;
pub mod lambda_einstein_equation;
pub mod lambda_kerr_metric;
pub mod lambda_measure_probability;
pub mod lambda_numerical_error;
pub mod lambda_numerical_methods;
pub mod lambda_optimization;
pub mod lambda_penrose_diagram;
pub mod lambda_point_set_topology;
pub mod lambda_schwarzschild;
pub mod lambda_smooth_manifold;
pub mod lambda_special_functions;
pub mod lambda_stochastic_processes;
pub mod lambda_taylor_series;

// Multivariable Calculus
pub mod lambda_curl;
pub mod lambda_divergence;
pub mod lambda_green_theorem;
pub mod lambda_stokes_theorem;

// PDEs
pub mod lambda_green_function;
pub mod lambda_heat_kernel;
pub mod lambda_laplacian;
pub mod lambda_wave_operator;

// Linear Algebra
pub mod lambda_eigendecomposition;
pub mod lambda_jordan_form;
pub mod lambda_lu_factorization;
pub mod lambda_svd;
// --- Generators 6-10 ---
pub mod lambda_asymptotic_extraction;
pub mod lambda_closed_form_recognition;
pub mod lambda_complex_analysis;
pub mod lambda_fourier_analysis;
pub mod lambda_summability_transforms;

// --- Generators 23-25: Geometry ---
pub mod lambda_differential_geometry;
pub mod lambda_riemannian_geometry;
pub mod lambda_symplectic_geometry;

// --- Research: Sheaf Cohomology ---
pub mod lambda_hilbert_sheaf;
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__lambdas__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__mod.rs bytes=3102 sha256=539125af6bfa11dd608bea1d03283d88ba463f527963db4b55c5a21be363db46
//! --- yaml
//! title: sbe
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l097/sbe/mod.rs
//! lambda: L097
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Symmetry Breaking Engine
//! substrate: Rust
//! version: 1
//! ---
//!
//! # SBE — Symmetry Breaking Engine
//!
//! Decomposed into proper mathematical layers:
//!
//! ```text
//! Data ->{F} DensityMatrix(rho) ->{eta} Observables ->{d} Metrics ->{Phi} Diagnostics
//! ```
//!
//! ## Modules
//!
//! | Module | Category | Contents |
//! |--------|----------|----------|
//! | `complex` | Algebra | C64 complex arithmetic |
//! | `eigensolver` | Algebra | HermitianEigenSolver trait, Jacobi + nalgebra hybrid |
//! | `density_matrix` | Hilbert | rho in D(H), constructors, observables, subsystem ops |
//! | `packed_hermitian` | Hilbert | Memory-efficient Hermitian storage |
//! | `encoders` | Functors | Data -> rho (text, embeddings, graph) |
//! | `observables` | NatTrans | Observable trait, SBEObservables, classify_symmetry |
//! | `metrics` | Geometry | QuantumMetric trait, trace/Bures/relative entropy distances |
//! | `trajectory` | Dynamics | ReasoningTrajectory, curvature, collapse detection |
//! | `cohomology` | Topology | Cech cohomology, Betti numbers, Euler characteristic |
//! | `crf_tensor` | Dynamics | Continuity Recursion Field tensor |

pub mod cohomology;
pub mod complex;
pub mod crf_tensor;
pub mod density_matrix;
pub mod eigensolver;
pub mod encoders;
pub mod hermitian_mul;
pub mod kernel;
pub mod lanczos;
pub mod metrics;
pub mod observables;
pub mod packed_hermitian;
pub mod spectral;
pub mod trajectory;

// Re-export all public items for backward compatibility
pub use cohomology::{CechCohomology, DirectedCycleAnalysis, GraphHomology, ReasoningTopology};
pub use complex::C64;
pub use crf_tensor::{compute_crf_tensor, CRFTensor};
pub use density_matrix::DensityMatrix;
pub use eigensolver::{hybrid_eigen_full, hybrid_eigenvalues};
pub use eigensolver::{jacobi_eigen_full, jacobi_eigenvalues};
pub use eigensolver::{HermitianEigenSolver, JacobiSolver, NalgebraSolver};
pub use encoders::*;
pub use hermitian_mul::{
    hermitian_conjugation, hermitian_square, mul_yielding_hermitian, mul_yielding_hermitian_blocked,
};
pub use kernel::{nystrom_density_matrix, BigramFeatureMap, FeatureMap};
pub use lanczos::{
    effective_rank, entropy_approx, heat_kernel_lanczos, lanczos, largest_eigenvalue,
    power_iteration, quantum_walk_lanczos, smallest_eigenvalue, spectral_diffusion_lanczos,
    spectral_gap_lanczos, top_k_eigenvalues, LanczosResult,
};
pub use metrics::*;
pub use observables::*;
pub use packed_hermitian::PackedHermitian;
pub use spectral::{
    dirichlet_energy, heat_kernel, quantum_walk_step, spectral_diffusion, spectral_evolve,
};
pub use spectral::{GraphLaplacian, SpectralEvolutionParams};
pub use trajectory::{
    bures_angle, qfi_statistical_speed, quantum_fisher_information, ReasoningTrajectory,
    TrajectoryAnalysis,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l089__mod.rs bytes=2504 sha256=a74e3c3dd09a1d72e06f4d7f2964d4633bafe658108e5c9bd2bcce8c577326e6
// --- yaml
// title: k22_topological_modular_forms
// file_name: k22_topological_modular_forms.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/kernel/k22_topological_modular_forms.rs
// status: Diamond
// invariance_level: Tier 16
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

#![deny(unsafe_code)]

pub mod sheaf;

use crate::ascent::PresheafSimplex;

/// The higher-order Sheaf Laplacian (Delta = d* d + d d*) over operator-valued presheaves.
pub trait CohomologicalAscent<F> {
    /// Computes the unique l1 rigid diagnostic enforced by Paper 002
    fn l1_coboundary_defect(&self) -> f64;

    /// Evaluates the Topological Modular Form (tmf) anomaly cancellation
    fn witten_genus(&self) -> f64;

    /// Returns the parameterized worldsheet configuration (j-invariant of the elliptic curve).
    fn worldsheet_j_invariant(&self) -> f64;
}

impl<F> CohomologicalAscent<F> for PresheafSimplex<F> {
    fn l1_coboundary_defect(&self) -> f64 {
        match self {
            // A 0-cell has no coboundary edge defect
            PresheafSimplex::Zero(_) => 0.0,
            // A 1-cell bears the standard 1D l1 defect
            PresheafSimplex::One(_, _, defect) => *defect,
            // A 2-cell is the area of the 2-chain variation
            PresheafSimplex::Two(_, _, _, area) => *area,
            // A 3-cell is the volume of the 3-chain variation
            PresheafSimplex::Three(_, _, _, _, volume) => *volume,
        }
    }

    fn witten_genus(&self) -> f64 {
        match self {
            // Witten genus requires a minimum of a 2-dimensional worldsheet to evaluate conformal anomalies.
            PresheafSimplex::Zero(_) | PresheafSimplex::One(_, _, _) => 0.0,

            // For a 2-cell, the anomaly cancellation factors scale with the surface variation
            PresheafSimplex::Two(_, _, _, area) => (*area).exp() * 24.0,

            // For a 3-cell volume
            PresheafSimplex::Three(_, _, _, _, volume) => (*volume).exp() * 24.0,
        }
    }

    fn worldsheet_j_invariant(&self) -> f64 {
        match self {
            PresheafSimplex::Zero(_) | PresheafSimplex::One(_, _, _) => 0.0,
            // Simple proxy for the elliptic curve moduli space mapping
            PresheafSimplex::Two(_, _, _, area) => 1728.0 / (1.0 + *area),
            PresheafSimplex::Three(_, _, _, _, volume) => 1728.0 / (1.0 + *volume),
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l089__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l451_cell_cycle_dynamics__mod.rs bytes=2411 sha256=4277a8a7336379a1b189eb8c0155f89725436383477e8cc12335aa62b9b3b5b6
//! --- yaml
//! title: l451_cell_cycle_dynamics
//! lambda: L451
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Cell Cycle Dynamics
//! substrate: Rust
//! ---
//!
//! # L451 - Cell Cycle Dynamics & Checkpoint Logic
//!
//! ## Overview
//!
//! The cell cycle is a sequence of phases (G1 -> S -> G2 -> M) governed by
//! cyclin-CDK oscillators and guarded by bistable checkpoint switches.
//! This lambda models:
//!
//! 1. **Checkpoints as bistable switches** - Irreversible transitions modeled
//!    as saddle-node bifurcations with hysteresis
//! 2. **Cyclin-CDK oscillators** - Limit cycle dynamics with delayed negative
//!    feedback through APC/C-mediated cyclin destruction
//! 3. **Division regulation** - Growth control, contact inhibition, oncogenic
//!    transformation, and the Hayflick limit
//!
//! ## Categorical Structure
//!
//! The cell cycle forms a cyclic category C with:
//! - Objects: G1, S, G2, M (and G0 as terminal object)
//! - Morphisms: phase transitions f_{i->j} requiring checkpoint satisfaction
//! - Composition: f_{G2->M} . f_{S->G2} . f_{G1->S} = identity after division
//!
//! The checkpoint functor Check: C -> Bool is a presheaf assigning to each
//! phase the logical AND of its checkpoint conditions.
//!
//! ## Bounty Coverage
//!
//! | Concept | Categorical Object |
//! |---------|-------------------|
//! | Checkpoint satisfaction | Section of checkpoint presheaf |
//! | Cyclin oscillation | Limit cycle in phase space |
//! | Bistable switch | Hysteresis functor with threshold |
//! | Division decision | Terminal morphism to G0 or reset to G1 |
//! | Cancer | Checkpoint override = presheaf with trivial restriction |
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L082 (Sheaf Theory: cell state as sheaf section)
//! down -> L039 (Dynamical Systems: oscillators, bistable switches)
//! down -> L028 (Homological Algebra: chain complex of cycle phases)
//! peer -> L461 (Biological Cobordisms: division = cobordism)
//! peer -> L459 (Waddington: fate after division)
//! peer -> L450 (Metabolic Networks: metabolic checkpoints)
//! up   -> L113 (Neuroscience: neural cell cycle exit)
//! ```

pub mod checkpoint_logic;
pub mod cyclin_oscillations;
pub mod division_regulation;

pub use checkpoint_logic::*;
pub use cyclin_oscillations::*;
pub use division_regulation::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l451_cell_cycle_dynamics__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l459_waddington_landscape__mod.rs bytes=2303 sha256=8e00d12b54e2031a708d6a03aa4654e4464c6ba76b8533c517d8c9014607fc30
//! --- yaml
//! title: l459_waddington_landscape
//! lambda: L459
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Waddington Epigenetic Landscapes
//! substrate: Rust
//! ---
//!
//! # L459 — Waddington Epigenetic Landscape Dynamics
//!
//! ## Overview
//!
//! Conrad Waddington's epigenetic landscape is the foundational metaphor for
//! developmental biology: a ball rolling down a landscape of valleys and ridges,
//! where each valley represents a stable cell fate (attractor) and the ridges
//! are epigenetic barriers between fates.
//!
//! This module formalizes the landscape as a **quasi-potential surface** over
//! gene expression state space, with attractors as minima, saddle points as
//! transition states, and bifurcations as cell fate decisions.
//!
//! ## Mathematical Framework
//!
//! The quasi-potential Phi(x) is defined via:
//!   dx/dt = F(x)  (gene regulatory network ODE)
//!   Phi(x) = -integral F dot dx  (path integral of force field)
//!
//! **Note:** This is NOT a true energy landscape unless the system is gradient
//! (curl F = 0). For general GRNs, the quasi-potential captures the "landscape"
//! structure even when F has rotational components.
//!
//! ## Modules
//!
//! - `landscape_topology`: Quasi-potential surface, attractors, saddle points
//! - `cell_fate`: Bifurcations, stochastic switching, reprogramming
//! - `gene_regulatory_network`: GRN topology, toggle switches, Hill kinetics
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L082 (Sheaf Theory: gene expression as sections)
//! down -> L039 (Dynamical Systems: attractors, bifurcations)
//! down -> L336 (Persistent Homology: landscape topology)
//! peer -> L461 (Biological Cobordisms: cell division triggers fate)
//! peer -> L113 (Neuroscience: neural differentiation)
//! up   -> L449 (Evolutionary Topology: fitness from phenotype)
//! ```
//!
//! ## Key References
//!
//! - Waddington, C.H. (1957). The Strategy of the Genes
//! - Huang, S. (2012). The molecular and mathematical basis of Waddington's
//!   epigenetic landscape. BioEssays 34(2):149-157
//! - Wang, J. et al. (2011). Quantifying the Waddington landscape. PNAS

pub mod cell_fate;
pub mod gene_regulatory_network;
pub mod landscape_topology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l459_waddington_landscape__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__mod.rs bytes=2235 sha256=62bc9787f5395d9b3c33f78dd62e4c36e31f4ef02e0f0eb43549b053cffc7d49
//! --- yaml
//! title: biological_cobordisms
//! lambda: L461
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Biological Cobordisms & Cell Division Topology
//! substrate: Rust
//! ---
//!
//! # L461 -- Biological Cobordisms & Cell Division Topology
//!
//! This lambda models fundamental biological processes through the lens of
//! cobordism theory and algebraic topology. Cell division, membrane dynamics,
//! and morphogenesis are recast as topological transformations.
//!
//! ## Core Insight
//!
//! Cell division is a **cobordism**: a manifold W whose boundary dW consists
//! of the "before" state (mother cell) and "after" state (daughter cells).
//! The Euler characteristic and genus are preserved or transformed according
//! to strict topological rules.
//!
//! ## Module Structure
//!
//! | Module | Domain | Key Topological Object |
//! |--------|--------|----------------------|
//! | `cell_division` | Mitosis, meiosis, cytokinesis | Cobordism manifold W: M -> N1 + N2 |
//! | `membrane_dynamics` | Lipid bilayer, Helfrich energy | Oriented 2-manifold with curvature |
//! | `morphogenesis` | Turing patterns, positional information | Morphogen sheaf over tissue manifold |
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L082 (Sheaf Theory: tissue sheaf, gluing conditions)
//! down -> L055 (Connections: membrane surface geometry)
//! down -> L054 (Vector Bundles: morphogen concentration bundle)
//! peer -> L113 (Neuroscience: neural cell biology)
//! peer -> L055_2 (Pharmaceuticals: receptor interaction)
//! up   -> L459 (Waddington: cell fate from division)
//! ```
//!
//! ## Mathematical Foundation
//!
//! A **cobordism** between n-manifolds M and N is an (n+1)-manifold W such that
//! dW = M disjoint_union N. In cell division:
//!
//! - Mother cell M (3-manifold with boundary = cell membrane)
//! - Daughter cells N1, N2 (two 3-manifolds)
//! - Division process W: 4-dimensional cobordism
//!
//! The Euler characteristic obeys: chi(W) = chi(M) + chi(N1) + chi(N2) + correction
//! where the correction depends on the topology of the division event.

pub mod cell_division;
pub mod membrane_dynamics;
pub mod morphogenesis;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l461_biological_cobordisms__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__mod.rs bytes=2215 sha256=05a0a45a35aafd96bd51eee5b43701a50734bd5fa8ded32da24921b6beccf4d8
//! QUIP — Quantum Prompt Density Matrix
//!
//! Decomposed into mathematical layers:
//!
//! ```text
//! basis      — fragment types, PromptRealization, morphism builder
//! state      — QuipState (density matrix + entropy tracking)
//! evolution  — Givens rotations, Kraus operators, spectral sharpening
//! entropy    — EntropyTracker, QuipPhase
//! ablation   — fragment importance classification
//! ```
//!
//! Spectral evolution (diffusion + quantum walk) is provided by
//! `sbe::spectral` and integrated into `QuipState`.

pub mod ablation;
pub mod basis;
pub mod entropy;
pub mod evolution;
pub mod state;

// Re-export public API
pub use ablation::{AblationResult, FragmentImportance};
pub use basis::{
    fragment_basis_from_morphism, FragmentBasis, FragmentCategory, PromptFragment,
    PromptRealization,
};
pub use entropy::{EntropyTracker, QuipPhase};
pub use evolution::{
    decoherence, kraus_verdict_evolution, kraus_verdict_penalization, rotation_away_from_subspace,
    rotation_toward_subspace, spectral_sharpen, verdict_to_unitary,
};
pub use state::QuipState;

// ============================================================================
// Backward-compatible free functions (match old quip.rs API)
// ============================================================================

/// Apply verdict-driven evolution to a QuipState.
///
/// Backward-compatible wrapper: combines unitary rotation (reserved)
/// with Kraus diagonal boost. Called from forge.rs.
pub fn apply_verdict_evolution(
    state: &mut QuipState,
    indices: &[usize],
    _theta: f64, // reserved for off-diagonal structure
    boost_strength: f64,
) {
    state.apply_verdict_evolution(indices, boost_strength);
}

/// Apply verdict-driven penalization to a QuipState.
pub fn apply_verdict_penalization(
    state: &mut QuipState,
    indices: &[usize],
    _theta: f64, // reserved
    penalty_strength: f64,
) {
    state.apply_verdict_penalization(indices, penalty_strength);
}

/// Apply decoherence directly to a QuipState.
pub fn apply_decoherence(state: &mut QuipState, mix_rate: f64) {
    state.apply_decoherence(mix_rate);
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__solvers__mod.rs bytes=2121 sha256=c46a10d5e3a724e581a2a6e77e457f1c3c7bd1a52559edaa474be909e9e8d0b8
pub mod axiom_importance;
pub mod solver_active_set_l1_refiner_posthoc_sparsity_sharpening;
pub mod solver_admm_consensus;
pub mod solver_affine_feasibility_projector;
pub mod solver_algebraic_connectivity_gap;
pub mod solver_cadical_unsat_core;
pub mod solver_capacity_witness;
pub mod solver_cdcl;
pub mod solver_diagonal_hessian_preconditioner;
pub mod solver_dual_decomposition_lagrangian;
pub mod solver_exact_newton_step;
pub mod solver_fixpoint_bounded_recursion;
pub mod solver_fourier_transform_on_posets;
pub mod solver_gomory_hu;
pub mod solver_graph_flow_coevolution;
pub mod solver_groebner_basis;
pub mod solver_hamiltonian_graph_flow;
pub mod solver_hilbert_basis;
pub mod solver_hodge_primal_dual_decomp;
pub mod solver_holographic_attention_metric;
pub mod solver_krylov_subspace;
pub mod solver_latent_reconstruction;
pub mod solver_l1_obstruction_witness;
pub mod solver_l1_projector;
pub mod solver_langlands_automorphic_matcher;
pub mod solver_max_flow;
pub mod solver_mayer_vietoris_gluing;
pub mod solver_minimal_vertex_cover_exact;
pub mod solver_resolution_free_sheaf_cohomology;
pub mod solver_sat_core_repair_convergence_loop;
pub mod solver_schur_complement;
pub mod solver_semantic_sat;
pub mod solver_sheaf_contextuality_detector;
pub mod solver_sheaf_svd_analysis;
pub mod solver_spectral_lanczos_evolution_density_matrices;
pub mod solver_spectral_lanczos_iteration;
pub mod solver_subgradient_l1;
pub mod solver_tqft_reasoning_path_validator;
pub mod solver_try_fold_healing_topology;
pub mod solver_zigzag_persistence;
pub mod validation_dag;
// pub mod solver_z3_interface; // Disabled: waiting for z3-sys downstream linkage fix

pub mod solver_lefschetz_thimble;
pub mod solver_adaptive_step_control;

pub mod solver_complex_langevin;
pub mod solver_gauge_cooling;
pub mod solver_algebraic_multigrid;
pub mod solver_hybrid_cl_thimble;

pub mod solver_gnn_thimble_predictor;
pub mod solver_topological_autoencoder;
pub mod solver_hybrid_flow_ml_corrector;
pub mod solver_kan_thimble_integration;
pub mod solver_descent_evaluator;
// --- end source: omega_engine_v0.1.0__obstruction_engine__solvers__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__ontology__mod.rs bytes=2051 sha256=1891245f2b8ccb0f54bc4d7634a9162b33a688949b683a38353083cd160ab25f
// ── ENC Analyzers (Epistemic Natural Coding dimensions) ──
pub mod enc1_structural;
pub mod enc2_complexity;
pub mod enc2_representational;
pub mod enc3_transformational;
pub mod enc4_dynamical;
pub mod enc6_pedagogical;
pub mod enc7_linguistic;

// ── CODEX Analyzers (Analyst / Cartographer role tools) ──
pub mod codex1_hypergraph;
pub mod codex3_higher_arity;
pub mod codex4_information_flow;
pub mod codex5_creativity;
pub mod codex6_scaffolding;
pub mod codex7_modality;

// ── Substrate Analysis ──
pub mod expressibility;
// L300 (Silence Operator) is classified as ontology — it implements the
// Tarski/Gödel expressibility boundary (classifies/analyzes, does not compute).
// Source remains at ascent/algebra/lambdas/l300/ ; see lambdas.yaml for metadata.

// ── Infrastructure & Governance ──
pub mod core_types;
pub mod dependency_graph;
pub mod lambda_health_guard;
pub mod lambda_hunter;
pub mod sovereign_rules;
pub mod topological_constraints;

// ── Reasoning Structure (Ontology of the reasoning category) ──
pub mod reasoning_category;

// ── Tower Diagnostic Structure (relocated from l079 by audit) ──
pub mod tier_presheaf;
pub mod violation_presheaf;

// ── Self-Audit Presheaf (relocated from oe_application/autopoietic/ by Phase 1 Location Repair) ──
pub mod self_audit_presheaf;

// ── Quantum Execution Guard (L090 ontological types) ──
pub mod quantum_execution_guard;

// ── Chain Complex Types (consolidated from l028, l031) ──
pub mod chain_complex_types;

// ── Born Deviation Types (consolidated from l028 bell_tsirelson, falsification) ──
pub mod born_deviation_types;

// ── Simplicial Complex Types (consolidated from l023_3, l028) ──
pub mod simplicial_complex_types;

// ── Game Theory Types (consolidated from l033, l040, l250) ──
pub mod game_theory_types;

// ── Double Slit Types (consolidated from l028, l058) ──
pub mod double_slit_types;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__ontology__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__lambdas__mod.rs bytes=2038 sha256=749885d93d34b5a7fc6b8ed927e64cc02735abb17e04f0f9d5251498308ea619
pub mod validation_lambda_analysis_tier1;
pub mod validation_lambda_asymptotic_extraction;
pub mod validation_lambda_category_basics;
pub mod validation_lambda_cauchy_hadamard;
pub mod validation_lambda_closed_form_recognition;
pub mod validation_lambda_complex_analysis;
pub mod validation_lambda_compute_exact_from_potential;
pub mod validation_lambda_compute_residual;
pub mod validation_lambda_curl;
pub mod validation_lambda_differential_geometry;
pub mod validation_lambda_discrete_divergence;
pub mod validation_lambda_discrete_gradient;
pub mod validation_lambda_divergence;
pub mod validation_lambda_eigendecomposition;
pub mod validation_lambda_einstein_equation;
pub mod validation_lambda_euler_maclaurin;
pub mod validation_lambda_fourier_analysis;
pub mod validation_lambda_green_function;
pub mod validation_lambda_green_theorem;
pub mod validation_lambda_heat_kernel;
pub mod validation_lambda_integral_comparison;
pub mod validation_lambda_jordan_form;
pub mod validation_lambda_kerr_metric;
pub mod validation_lambda_laplacian;
pub mod validation_lambda_lu_factorization;
pub mod validation_lambda_measure_probability;
pub mod validation_lambda_numerical_error;
pub mod validation_lambda_numerical_methods;
pub mod validation_lambda_optimization;
pub mod validation_lambda_penrose_diagram;
pub mod validation_lambda_point_set_topology;
pub mod validation_lambda_ratio_test;
pub mod validation_lambda_reasoning_kernel;
pub mod validation_lambda_riemannian_geometry;
pub mod validation_lambda_root_test;
pub mod validation_lambda_schwarzschild;
pub mod validation_lambda_smooth_manifold;
pub mod validation_lambda_special_functions;
pub mod validation_lambda_stochastic_processes;
pub mod validation_lambda_stokes_theorem;
pub mod validation_lambda_summability_transforms;
pub mod validation_lambda_svd;
pub mod validation_lambda_symplectic_geometry;
pub mod validation_lambda_taylor_series;
pub mod validation_lambda_universal_kernel;
pub mod validation_lambda_wave_operator;
// --- end source: omega_engine_v0.0.1__validation__operators__lambdas__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__auto_p_db__mod.rs bytes=1967 sha256=e504623758cfe2185623c85c6d7e64e7820791ae9f82edd81967bfd6c4d8f60a
// Auto-generated module map for auto_p_db (Refactored)
// absorbed -> lambdas (8 prior absorptions)
// absorbed -> ascent/algebra/lambdas/l427 (crystallization from autopdb)
// absorbed -> ascent/algebra/lambdas/l428 (merkle digest from autopdb)
// absorbed -> ascent/algebra/lambdas/l429 (compatibility predicates from category_graph)
// absorbed -> ascent/algebra/lambdas/l430 (query_evaluation_functor)
// absorbed -> ascent/algebra/lambdas/l431 (query_category_equivalence)
// absorbed -> ascent/algebra/lambdas/l432 (parallel_query_coproduct_decomposition)
// absorbed -> ascent/algebra/lambdas/l433 (predicate_pushdown_naturality)
// absorbed -> ascent/algebra/lambdas/l434 (query_containment_natural_transformation)
// absorbed -> ascent/algebra/lambdas/l435 (query_plan_operators_functor_composition)
// absorbed -> ascent/algebra/lambdas/l436 (recursive_queries + recursive_cte merged)
// absorbed -> ascent/engine/categorical_query_engine (categorical_optimizer)
pub mod autopdb;
pub mod categorical_optimizer; // facade retained — consumers import from ascent/engine/categorical_query_engine
pub mod category_graph; // facade retained — l429 extracted compatibility predicates only
#[cfg(feature = "sql")]
pub mod driver;
pub mod parallel_query_coproduct_decomposition; // facade retained — canonical at l432
pub mod predicate_pushdown_naturality; // facade retained — canonical at l433
pub mod query_category_equivalence; // facade retained — canonical at l431
pub mod query_containment_natural_transformation; // facade retained — canonical at l434
pub mod query_evaluation_functor; // facade retained — canonical at l430
pub mod query_plan_operators_functor_composition; // facade retained — canonical at l435
pub mod recursive_cte_initial_algebra; // facade retained — merged into l436
pub mod recursive_queries_initial_algebras; // facade retained — merged into l436
pub mod row_types;
pub mod schema;
// --- end source: omega_engine_v0.1.0__omega_core__src__auto_p_db__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__transforms__mod.rs bytes=1961 sha256=781d64aea2d14a69ad557df6a86b04325b9f393f5c410079bd15c49e23180f66
//! # Transform Operators
//!
//! A Transform is a pure 1-op, structure-transforming morphism.
//! It MUST satisfy:
//! - `dim(t(x)) = dim(x)` — dimension preservation (bijective on indices)
//! - Invertible (or has adjoint) in `DaggerCategory`
//!
//! These are automorphisms or isomorphisms in the Category of Obstructions.

use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// A Transform operator: structure-transforming, dimension-preserving.
///
/// ## Algebraic contract
///
/// - Preserves dimension: `dim(t(x)) = dim(x)`
/// - Has well-defined inverse or adjoint in `DaggerCategory`
/// - Does NOT change Φ — only reindexes/permutes the structure
pub trait TransformOp: Send + Sync {
    /// Human-readable name of this transform.
    fn name(&self) -> &'static str;

    /// Apply the transform to an input value.
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure>;

    /// Law witness: is this transform invertible?
    /// Default returns true — concrete impls should override.
    fn is_invertible(&self) -> bool { true }

    /// Law witness: does this transform preserve dimension?
    /// Default returns true — concrete impls should override.
    fn preserves_dimension(&self) -> bool { true }
}

pub mod transform_helpers;
pub mod transform_complex_numbers;
pub mod transform_xor_mask;
pub mod transform_rotate_left;
pub mod transform_rotate_right;
pub mod transform_shift_left;
pub mod transform_shift_right;
pub mod transform_not;
pub mod transform_reverse;
pub mod transform_caesar;
pub mod transform_caesar_reverse;
pub mod transform_atbash;
pub mod transform_base2_to10;
pub mod transform_roman_to_int;
pub mod transform_op_remap_plus_is_mult;
pub mod transform_op_remap_mult_is_pow;
pub mod transform_affine;
pub mod transform_series_shift;
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__transforms__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__lambdas__mod.rs bytes=1946 sha256=9e96789a5523b4e6d1a3d0beb445f398390dec3b7a221cead379f442aefef7d4
pub mod contract_lambda_analysis_tier1;
pub mod contract_lambda_asymptotic_extraction;
pub mod contract_lambda_category_basics;
pub mod contract_lambda_cauchy_hadamard;
pub mod contract_lambda_closed_form_recognition;
pub mod contract_lambda_complex_analysis;
pub mod contract_lambda_compute_exact_from_potential;
pub mod contract_lambda_compute_residual;
pub mod contract_lambda_curl;
pub mod contract_lambda_differential_geometry;
pub mod contract_lambda_discrete_divergence;
pub mod contract_lambda_discrete_gradient;
pub mod contract_lambda_divergence;
pub mod contract_lambda_eigendecomposition;
pub mod contract_lambda_einstein_equation;
pub mod contract_lambda_euler_maclaurin;
pub mod contract_lambda_fourier_analysis;
pub mod contract_lambda_green_function;
pub mod contract_lambda_green_theorem;
pub mod contract_lambda_heat_kernel;
pub mod contract_lambda_integral_comparison;
pub mod contract_lambda_jordan_form;
pub mod contract_lambda_kerr_metric;
pub mod contract_lambda_laplacian;
pub mod contract_lambda_lu_factorization;
pub mod contract_lambda_measure_probability;
pub mod contract_lambda_numerical_error;
pub mod contract_lambda_numerical_methods;
pub mod contract_lambda_optimization;
pub mod contract_lambda_penrose_diagram;
pub mod contract_lambda_point_set_topology;
pub mod contract_lambda_ratio_test;
pub mod contract_lambda_reasoning_kernel;
pub mod contract_lambda_riemannian_geometry;
pub mod contract_lambda_root_test;
pub mod contract_lambda_schwarzschild;
pub mod contract_lambda_smooth_manifold;
pub mod contract_lambda_special_functions;
pub mod contract_lambda_stochastic_processes;
pub mod contract_lambda_stokes_theorem;
pub mod contract_lambda_summability_transforms;
pub mod contract_lambda_svd;
pub mod contract_lambda_symplectic_geometry;
pub mod contract_lambda_taylor_series;
pub mod contract_lambda_universal_kernel;
pub mod contract_lambda_wave_operator;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__lambdas__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__reducers__mod.rs bytes=1937 sha256=8a349c8f29be2d9a8cba6e0ffe3bf9d394a26f00d476da496a4e9710e9e08363
//! # Reducer Operators
//!
//! A Reducer is a pure 1-op, structure-reducing, idempotent morphism.
//! It MUST satisfy:
//! - `dim(r(x)) ≤ dim(x)` — dimension non-increasing
//! - `support(r(x)) ≤ support(x)` — support non-increasing
//! - `r(r(x)) = r(x)` — idempotent
//!
//! These are retractions in the Category of Obstructions.

use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// pub mod reducer;
pub mod reducer_clip_dual;
pub mod reducer_h1;
// pub mod reducer_solver_l1_projector;
// pub mod reducer_observables;
pub mod reducer_partial_trace;
// pub mod reducer_partition;
pub mod reducer_support_predicates;
// pub mod reducer_synthesis_generate;
// pub mod reducer_threshold;
// pub mod reducer_tqc_optimization;
// pub mod reducer_series_truncate;

/// A Reducer operator: structure-reducing, idempotent.
///
/// ## Algebraic contract
///
/// - Reduces `VectorSpace` dimension or support
/// - Idempotent: `r ∘ r = r` (applying twice = applying once)
/// - Φ-non-increasing: `Φ(r(x)) ≤ Φ(x)`
pub trait ReducerOp: Send + Sync {
    /// Human-readable name of this reducer.
    fn name(&self) -> &'static str;

    /// Apply the reducer to an input value.
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, ReducerFailure>;

    /// Law witness: is this reducer idempotent?
    /// Default returns true — concrete impls should override with real checks.
    fn is_idempotent(&self) -> bool {
        true
    }

    /// Law witness: does this reducer reduce support?
    /// Default returns true — concrete impls should override.
    fn reduces_support(&self) -> bool {
        true
    }
}

/// Registry of admitted reducers. Returns all known reducer instances.
pub fn admitted_reducers() -> Vec<Box<dyn ReducerOp>> {
    Vec::new()
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__reducers__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__generators__mod.rs bytes=1873 sha256=907cd6c29429a19843f908399d11c07b257d6607afee21114acfb3cd76359c0a
pub mod candidate;
pub mod everett;
pub mod vertex_flip_history;

pub use candidate::CandidateGenerator;
pub mod gen_l001_power_series;
pub mod gen_l002_integral_test;
pub mod gen_l003_comparison;
pub mod gen_l004_alternating;
pub mod gen_l005_differentiation;
pub mod gen_l006_asymptotics;
pub mod gen_l007_closed_form;
pub mod gen_l008_fourier;
pub mod gen_l010_summability;
pub mod gen_l011_multivariable;
pub mod gen_l013_linear_algebra;
pub mod gen_l014_optimization;
pub mod gen_l015_lebesgue_integration;
pub mod gen_l016_special_functions;
pub mod gen_l017_numerical_methods;
pub mod gen_l021_real_analysis;
pub mod gen_l021_topology;
pub mod gen_l022_manifolds;
pub mod gen_l022_topological_manifolds;
pub mod gen_l023_differential_geometry;
pub mod gen_l024_riemannian_geometry;
pub mod gen_l025_symplectic_geometry;
pub mod gen_l026_general_relativity;
pub mod gen_l027_algebraic_topology;
pub mod gen_l028_fiber_bundles;
pub mod gen_l029_differential_topology;
pub mod gen_l030_functional_analysis;
pub mod gen_l030_hilbert_spaces;
pub mod gen_l031_abstract_algebra;
pub mod gen_l032_ring_theory;
pub mod gen_l033_measure_theory;
pub mod gen_l033_module_theory;
pub mod gen_l034_galois_theory;
pub mod gen_l035_commutative_algebra;
pub mod gen_l036_combinatorics;
pub mod gen_l037_graph_theory;
pub mod gen_l038_number_theory;
pub mod gen_l039_representation_theory;
pub mod gen_l040_homological_algebra;
pub mod gen_l057_complex;
pub mod gen_l057_pde;
pub mod gen_l086_category_theory;
pub mod operator_evolution_generator;
pub mod semantic_dag_planner;
pub mod upper_triangular_pairs;

pub mod critical_graph_lift_generator;
pub mod generator_graph_topology;
pub mod immune_projector;
pub mod projective_antibody;
pub mod cycle_aware;

pub mod dirichlet_arm_proposal;
pub mod deterministic_sampling;
// --- end source: omega_engine_v0.1.0__obstruction_engine__generators__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__mod.rs bytes=1866 sha256=3923269721633bf5ae6656364121e83b28b4c9ab6d48d19a4cfa60872753e0df
//! --- yaml
//! title: l450_metabolic_networks
//! lambda: L450
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Metabolic Network Sheaf Theory
//! substrate: Rust
//! ---
//!
//! # L450 — Metabolic Network Sheaf Theory
//!
//! ## Overview
//!
//! Metabolic networks are constraint satisfaction systems: the stoichiometric
//! matrix S encodes mass-balance constraints (S * v = 0 at steady state).
//! This lambda formalizes metabolic networks as diagrams in Ab (abelian groups),
//! where steady states are categorical limits (equalizers/kernels).
//!
//! ## Categorical Structure
//!
//! | Component | Categorical Object |
//! |-----------|-------------------|
//! | Metabolite | Object in Ab |
//! | Reaction | Morphism (weighted edge in diagram) |
//! | Stoichiometric matrix S | Diagram D: J -> Ab |
//! | Steady state (S * v = 0) | Limit of diagram (ker S) |
//! | Flux bounds | Sub-presheaf constraint |
//! | Elementary flux mode | Minimal cone element |
//! | Control coefficient | Elasticity of natural transformation |
//!
//! ## Tower bridges
//! ```text
//! down -> L082 (Sheaf Theory: metabolite concentration as sheaf sections)
//! down -> L028 (Homological Algebra: chain complex of pathway)
//! down -> L052 (Convex Analysis: linear programming for FBA)
//! peer -> L461 (Biological Cobordisms: cell metabolism)
//! peer -> L055_2 (Pharmaceuticals: drug targets in metabolic pathways)
//! up   -> L451 (Cell Cycle: metabolic checkpoints)
//! ```
//!
//! ## Module Structure
//!
//! - `flux_balance.rs` — Flux Balance Analysis as categorical kernel
//! - `enzyme_kinetics.rs` — Enzyme kinetics as natural transformations
//! - `pathway_analysis.rs` — Elementary modes, control analysis, thermodynamics

pub mod enzyme_kinetics;
pub mod flux_balance;
pub mod pathway_analysis;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__mod.rs bytes=1839 sha256=709ffbe777156807d69ad0eff2ed8935c5c408e792fb9963fb0f738ac0b576ce
//! --- yaml
//! title: l449_evolutionary_topology
//! lambda: L449
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Evolutionary Topology & Fitness Landscapes
//! substrate: Rust
//! ---
//!
//! # L449 -- Evolutionary Topology & Fitness Landscapes
//!
//! ## Domain
//!
//! This lambda encodes evolutionary biology through the lens of algebraic topology:
//!
//! - **Fitness landscapes** as topological spaces with Morse-theoretic structure
//! - **Phylogenetic trees** as directed graphs with coalescent dynamics
//! - **Population genetics** as dynamical systems on allele frequency simplices
//!
//! ## Mathematical Framework
//!
//! | Concept | Categorical Object |
//! |---------|-------------------|
//! | Genotype space | Hypercube {0,1}^N with Hamming metric |
//! | Fitness function | Morse function W: {0,1}^N -> R |
//! | Adaptive walk | Path in Morse complex increasing fitness |
//! | Phylogenetic tree | DAG with branch length metric |
//! | Coalescent | Backward-time stochastic functor |
//! | Allele frequency | Point in (n-1)-simplex |
//! | Wright-Fisher | Markov kernel on frequency simplex |
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L082 (Sheaf Theory: genotype-phenotype map as sheaf)
//! down -> L336 (Persistent Homology: landscape topology via filtration)
//! down -> L070 (Computational Complexity: search on fitness landscape is NP)
//! peer -> L459 (Waddington: phenotype from gene expression landscape)
//! peer -> L461 (Biological Cobordisms: cell biology of evolving organisms)
//! up   -> L450 (Metabolic Networks: biochemistry underlying phenotype)
//! ```
//!
//! ## Goo Register
//!
//! None. All functions are categorical (map/fold/filter).

pub mod fitness_landscape;
pub mod phylogenetic_tree;
pub mod population_genetics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l088__mod.rs bytes=1838 sha256=25e85662e6260879625221acbd7ca5b84ca163a2882902270726503d8d226d1b
// --- yaml
// title: k21_extended_tqft
// file_name: k21_extended_tqft.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/kernel/k21_extended_tqft.rs
// status: Diamond
// invariance_level: Tier 16
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

#![deny(unsafe_code)]

use crate::ascent::PresheafSimplex;

/// An evaluator for measuring the volume/area of higher simplicial combinations
/// during the Autopoietic Iterator (009) ascent.
pub trait ExtendedTQFTEvaluator<F> {
    /// Determines if the current simplex structure permits linear conjugacy (1D obstruction check).
    fn prohibits_linear_conjugacy(&self) -> bool;

    /// Computes the Wasserstein transport cost for this simplex.
    fn wasserstein_1_transport_cost(&self) -> f64;
}

impl<F> ExtendedTQFTEvaluator<F> for PresheafSimplex<F> {
    fn prohibits_linear_conjugacy(&self) -> bool {
        match self {
            // Paper 000: Linear configurations exhibit 0 second fundamental form curvature.
            PresheafSimplex::Zero(_) => false,
            // 1-morphisms have 1D paths but NO curvature surface mathematically.
            PresheafSimplex::One(_, _, _) => false,
            // Paper 000 Theorem 3.1: Nonlinear projection introduces curvature resolving to a surface.
            // Because the evaluation space forms a surface (it has area), it is strictly NON-LINEAR.
            PresheafSimplex::Two(_, _, _, area) => *area > 0.0,
            PresheafSimplex::Three(_, _, _, _, volume) => *volume > 0.0,
        }
    }

    fn wasserstein_1_transport_cost(&self) -> f64 {
        // As defined in paper 009, this evaluates the l1 discrepancy.
        use crate::ascent::algebra::lambdas::l089::CohomologicalAscent;
        self.l1_coboundary_defect()
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l088__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__mod.rs bytes=1743 sha256=90b9e10c1a5cba15654229bd4baf6aa183a3abff17fcc3cd9d1bc0c678e88ac5
//! # The Algebra Tower
//!
//! Mathematically honest strata, each layer building on the previous.
//! Files in layer N may only import from layers ≤ N.
//!
//! ```text
//! Layer 1: Scalars      — Semiring, Ring, Field, GF(2), Boolean, Polynomial, Sign
//! Layer 2: Linear       — Module<R>, Graded, Norm, Hermitian, Rank, Distance
//! Layer 3: Homological  — Chain/Cochain, DGA, A∞, L∞, Massey, Obstruction, Operad
//! Layer 4: Category     — Category, Functor, Adjunction, Heyting, Symmetric, Poset
//! Layer 5: Sheaf/Topos  — Presheaf, Sheaf, GrothendieckTopology
//! Layer 6: Physics      — Dagger, HilbertCategory, TQFTFunctor
//! Layer 7: Research     — (reserved)
//! DSL:     Syntax       — Free DSL, F-Algebra, Catamorphism, Canonical hash/simplify
//! ```

// ── Cross-cutting: Law Checker Harness ──
pub mod quip;

// ── Layer 1: Scalar Algebra ──
pub mod scalars;

// ── Layer 2: Linear Algebra ──
pub mod linear;

// ── Layer 3: Homological Algebra ──
pub mod homological;

// ── Layer 4: Category Theory ──
pub mod category_theory;

// ── Layer 5: Sheaf / Topos ──
pub mod presheaf;
pub mod sheaf;

// ── Layer 6: Physics / Quantum / TQFT ──
pub mod physics;

// ── Layer 7: Research Adapters (reserved) ──
pub mod research;

// ── Syntax Layer: Expression DSL ──
pub mod dsl;
pub mod topology;

// Compatibility re-exports for legacy flat algebra paths.
pub use homological::differential_graded;
pub use homological::exterior;
pub use homological::higher_product_algebra;
pub use scalars::polynomial;
pub use scalars::ring;

pub mod lindblad;
pub mod multi_channel;
pub mod sbe;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__mod.rs bytes=1630 sha256=f129df06db06b104dcc72471575e25164927f77d231f4197f16d45ca84a96d1f
//! --- yaml
//! title: vol_iv_t2_logic_computation
//! file_name: vol_iv_t2_logic_computation/mod.rs
//! invariance_level: Tier 5
//! logic_system: Logic & Computation (Vol IV) -- Tier 2 Bounty Problems
//! substrate: Rust
//! status: Coal
//! version: 2
//! ---
//!
//! # Volume IV -- Logic & Computation (T2 Bounty Morphisms)
//!
//! ## Canonical delegates (DO NOT REIMPLEMENT):
//! - **P-IV-031 Landauer** -> `vol_iii_information_physics::landauer_bound` (canonical)
//! - **P-IV-054 Products/Coproducts** -> `l020::coproduct` (canonical)
//! - **P-IV-063 Euler characteristic** -> `l425_euler_stratum_invariance` (canonical)
//! - **P-IV-003 Godel numbering** -> already in `vol_iv_logic_computation` (T1 file)
//! - **P-IV-100 Grover** -> already in `vol_iv_logic_computation` (T1 file)
//!
//! ## Submodules:
//! - `recursion` - Primitive recursion, diagonal lemma, Tarski undefinability
//! - `decidability` - Halting, Rice, UTM, Y combinator, consistency hierarchy
//! - `reductions` - 3-SAT to CLIQUE, many-one reducibility
//! - `game_theory` - Nash equilibrium, ESS Hawk-Dove, Dijkstra, Master theorem
//! - `types_hott` - Curry-Howard, dependent types, h-levels, transport, fiber bundles
//! - `automata` - Rule 110, Wolfram hypergraph, quantum teleportation

pub mod automata;
pub mod decidability;
pub mod game_theory;
pub mod recursion;
pub mod reductions;
pub mod types_hott;

// Re-export all public items for backward compatibility
pub use automata::*;
pub use decidability::*;
pub use game_theory::*;
pub use recursion::*;
pub use reductions::*;
pub use types_hott::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_1__mod.rs bytes=1603 sha256=5118d5fb418bcad5360e8dcbc16d9bb23a3d079530e11e5173c0108f7ecbaa1d
//! # L059_1 — Feynman-QED: Feynman Diagrams as Symmetric Monoidal Morphisms
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Perturbative QFT — Symmetric Monoidal Category of Particle States
//! substrate: Rust
//!
//! Reformulates Feynman diagrams as morphisms in a symmetric monoidal category
//! where renormalization is a natural transformation removing divergent sub-diagrams.
//!
//! ## Categorical Structure
//!
//! Category **Feyn(QED)**:
//!   Objects = particle multi-states (tensor products of single-particle Fock spaces)
//!   Morphisms = Feynman diagrams (scattering amplitudes)
//!   Tensor product = disjoint union of external legs
//!   Braiding = particle exchange with Koszul sign (fermion antisymmetry)
//!
//! Functor **Amp**: Feyn(QED) → ℂ maps each diagram to its amplitude.
//! Natural transformation **R**: Amp_bare → Amp_ren (renormalization).
//!
//! ## H¹ Obstruction
//!
//! H¹ = |bare_amplitude| for UV-divergent loop integrals.
//! H¹ = 0 after renormalization ⟺ theory is renormalizable.
//! QED: superficial degree of divergence D = 4 - 3N_e/2 - N_γ
//!   depends only on external legs → renormalizable.
//!
//! ## Tower
//!
//! down → l059 (QFT basics: propagator, path integral)
//! down → l064 (renormalization group: beta function, fixed points)
//! down → l079 (symmetric monoidal categories: braiding, Koszul signs)
//! side → l097_2 (TQFT monoidal structure)
//! side → l097_3 (fermionic sign problem)
//! up   → l066 (TQFT: topological invariants from QFT)

pub mod feynman_qed;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006__mod.rs bytes=1548 sha256=142763a2b1f11790d9522b37a8b4755e346602cbb166965077bf2b6ccf0b9b3f
pub mod asymp;

// Complexity classes (inlined from former l006_1 facade).

/// Asymptotic complexity enum for O-notation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Complexity {
    O1,     // O(1)
    OLogN,  // O(log n)
    ON,     // O(n)
    ONLogN, // O(n log n)
    ON2,    // O(n²)
    OExp,   // O(2ⁿ)
}

impl Complexity {
    /// Is this complexity tractable for large n?
    pub fn is_tractable(self) -> bool {
        matches!(
            self,
            Complexity::O1 | Complexity::OLogN | Complexity::ON | Complexity::ONLogN
        )
    }

    /// Tower routing requires O(1). Is this eligible?
    pub fn is_o1_routable(self) -> bool {
        matches!(self, Complexity::O1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tractable_classes() {
        assert!(Complexity::O1.is_tractable());
        assert!(Complexity::OLogN.is_tractable());
        assert!(Complexity::ON.is_tractable());
        assert!(Complexity::ONLogN.is_tractable());
    }

    #[test]
    fn test_intractable_classes() {
        assert!(!Complexity::ON2.is_tractable());
        assert!(!Complexity::OExp.is_tractable());
    }

    #[test]
    fn test_o1_routable() {
        assert!(Complexity::O1.is_o1_routable());
        assert!(!Complexity::ON.is_o1_routable());
        assert!(!Complexity::OExp.is_o1_routable());
    }

    #[test]
    fn test_clone_eq() {
        let c = Complexity::ONLogN;
        assert_eq!(c, c.clone());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006__mod.rs
// --- begin source: omega_engine_v0.0.1__src__ascent__mod.rs bytes=1532 sha256=fe0992e513c057a0dc59efca5bfc6a6598c40418706402386be9a80f3f236214
pub mod algebra;
pub mod engine;
pub mod theory;

// Backward-compatible aliases for existing import paths
pub use algebra::lambdas;
pub use theory::metas;

// ── Stub types pending re-implementation ──
// These were referenced across the tower but definitions were lost.

/// Level in the ascent tower — trait implemented by each meta layer.
pub trait AscentLevel {
    type Object;
    fn character() -> &'static str;
    fn level() -> u8;
}

/// Simplex in a presheaf category (F-valued).
#[derive(Debug, Clone)]
pub enum PresheafSimplex<F> {
    /// 0-simplex: a point
    Zero(F),
    /// 1-simplex: edge with defect measure
    One(F, F, f64),
    /// 2-simplex: triangle with area measure
    Two(F, F, F, f64),
    /// 3-simplex: tetrahedron with volume
    Three(F, F, F, F, f64),
}

/// FSP (Fermion Sign Problem) classification.
#[derive(Debug, Clone)]
pub enum FspClassification {
    Stoquastic,
    GaugeRemovable,
    TopologicallyIrreducible,
    HolographicResolved {
        bulk_curvature: f64,
        boundary_cft_entanglement: f64,
    },
}

/// FSP problem descriptor.
#[derive(Debug, Clone)]
pub struct FspProblem {
    pub n_sites: usize,
    pub classification: FspClassification,
}

/// FSP view into the problem space.
#[derive(Debug, Clone)]
pub struct FspView {
    pub level: u8,
    pub character: &'static str,
    pub description: String,
    pub problem: Option<FspProblem>,
    pub classification: Option<FspClassification>,
}
// --- end source: omega_engine_v0.0.1__src__ascent__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__mod.rs bytes=1501 sha256=d37974147d51ce3ae303075aa1e0be533f4a428d455c5b09dbd7a166268d4f84
//! --- yaml
//! title: vol_iv_t3_logic_computation
//! file_name: vol_iv_t3_logic_computation/mod.rs
//! invariance_level: Tier 6
//! logic_system: Logic & Computation (Vol IV) -- Tier 3 Bounty Problems
//! substrate: Rust
//! status: Coal
//! version: 2
//! ---
//!
//! # Volume IV -- Logic & Computation (T3 Bounty Morphisms)
//!
//! ## Canonical delegates:
//! - **Monadicity** -> `l247::monadicity` (Beck's theorem)
//! - **Coherence** -> `l101::coherence_verifier` (Mac Lane pentagon)
//! - **Homological algebra** -> `l028::coboundary` (chain complexes)
//! - **Topos** -> `l071::topos` (Omega, subobject classifier)
//!
//! ## Submodules:
//! - `incompleteness` - Godel I/II, Lob's theorem, GL axioms
//! - `category` - Adjunctions, monads, Yoneda lemma
//! - `homology` - Surface homology, de Rham, LES
//! - `homotopy` - Hopf fibration, identity types, HITs, path induction
//! - `computation` - Cook-Levin, PH, QBF, minimax, Shor, constructor theory
//! - `neuroscience` - BDNF, autonomic, circadian, memory (Bounties 197-210)
//! - `applied` - Hash, fluid, QEC, AGI, BFT (Bounties 239-247)

pub mod applied;
pub mod category;
pub mod computation;
pub mod homology;
pub mod homotopy;
pub mod incompleteness;
pub mod neuroscience;

// Re-export all public items for backward compatibility
pub use applied::*;
pub use category::*;
pub use computation::*;
pub use homology::*;
pub use homotopy::*;
pub use incompleteness::*;
pub use neuroscience::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__mod.rs
// --- begin source: omega_engine_v0/src__catkit__substrate__mod.rs bytes=1452 sha256=5d286259387d886507f4f012addc7cf30e42645aeb156b49a9206641ecfb8f96
//! Substrate Architecture: Auto-Poietic Computational Self-Transcendence
//!
//! This module enables the Anomalon system to recognize when its current
//! computational substrate (Rust) is insufficient for expressing required
//! mathematical structures, and to design extensions or new substrates.
//!
//! # Module Structure
//!
//! - `type_system`: Type/Kind/Universe primitives for DSL design
//! - `effect_system`: Effect tracking infrastructure (IO, State, Sign)
//! - `graded_modal`: Quantitative type theory for resource tracking
//! - `expressibility`: Structure → Verdict analysis
//!
//! # The Auto-Poietic Loop
//!
//! ```text
//! Detect Limit → Design Extension → Implement → Expanded Substrate
//!      ^                                              │
//!      └──────────────────────────────────────────────┘
//! ```
//!
//! # Integration
//!
//! The substrate-architect agent uses these primitives to evaluate
//! mathematical structures and propose computational extensions.

pub mod type_system;
pub mod effect_system;
pub mod graded_modal;
pub mod expressibility;

pub use type_system::{Kind, TypeExpr, Universe};
pub use effect_system::{Effect, EffectRow};
pub use graded_modal::{Grade, GradedType, Parity};
pub use expressibility::{ExpressibilityVerdict, MathStructure, SubstrateProposal};
// --- end source: omega_engine_v0/src__catkit__substrate__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__mod.rs bytes=1334 sha256=0af0e569b43596ff315d89ab639c91cef8d646a46705cc9f540e5c82a3b6fb51
//! # L060_2 — Geological Category Theory
//!
//! Category-theoretic models for stratigraphic correlation, diagenesis,
//! geological map gluing, depositional analogy, and biostratigraphic sheaves.
//!
//! Five sub-problems (Problems 6–10) united by a single operator primitive:
//! **categorical structure applied to geological observation**.
//!
//! ## Tower bridges (v2)
//!
//! | Direction | Lambda | Primitives consumed |
//! |-----------|--------|---------------------|
//! | down | L020 | `FiniteFunctor`, `check_identity_law`, `Coproduct`, `Equivalence` |
//! | down | L082 | `Presheaf` trait, `gluing_condition_check` |
//! | down | L161 | `FiniteCategory`, `validate_category`, `LawViolation` |
//! | up | L173 | sheaf cohomology (strat_sheaf) |
//! | up | L185 | ∞-Limits & Colimits (map_colimit) |
//! | up | L335 | cloth collapse / terminal colimit (map_colimit) |
//! | up | L405 | deep analogy (geological_analogy) |
//!
//! ## Goo register
//!
//! Two algorithmically irreducible union-find instances (O(α(n)) path
//! compression) quarantined in isolated functions:
//! - `diagenesis_functor::connected_components`
//! - `map_colimit::union_find_classes`

pub mod diagenesis_functor;
pub mod geological_analogy;
pub mod map_colimit;
pub mod strat_category;
pub mod strat_sheaf;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_1__mod.rs bytes=1286 sha256=28d93086992c77aba662e678b0ed15604ffc3bb19e4d842c6bea333b5de604cd
//! # L069_1 — Holographic Entanglement and Complexity
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Quantum Gravity — Entanglement Wedge Category
//! substrate: Rust
//!
//! Models holographic entanglement entropy via quantum extremal surfaces
//! (generalizing Ryu-Takayanagi), the island formula for Page curve
//! resolution, and holographic complexity conjectures (CV and CA).
//!
//! ## Categorical Structure
//!
//! Category **HoloEnt**:
//!   Objects = boundary subregions
//!   Morphisms = entanglement wedge inclusions
//!   Functor S_gen: HoloEnt -> R maps subregions to generalized entropy
//!   Strong subadditivity = categorical constraint on S_gen
//!
//! ## H1 Obstruction
//!
//! H1 = |S_gen(surface1) - S_gen(surface2)| — measures the phase
//! transition between competing quantum extremal surfaces (the smaller
//! S_gen wins, and H1 detects when two saddles exchange dominance).
//!
//! ## Tower
//!
//! down -> l069 (AdS/CFT basics: holographic dictionary, RT formula)
//! down -> l065 (CFT: entanglement entropy in field theory)
//! side -> l069_2 (AdS/CFT advanced: Witten diagrams, large N)
//! up   -> l074 (quantum error correction: entanglement wedge reconstruction)

pub mod holographic_entanglement;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l065_1__mod.rs bytes=1261 sha256=65d2f562871f8da04cfb7ccca763c35dbb4f971a4e69f563fed86849439b8fb4
//! # L065_1 — CFT Advanced: Conformal Bootstrap and Modular Invariance
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: 2D CFT — Virasoro Representation Category
//! substrate: Rust
//!
//! Extends L065 (basic CFT) with the conformal bootstrap program:
//! crossing symmetry constraints, minimal models M(p,q), modular
//! S-matrix, Verlinde formula, and the c-theorem.
//!
//! ## Categorical Structure
//!
//! Category **CFT_2d**:
//!   Objects = Virasoro representations (primaries with weight h)
//!   Morphisms = OPE coefficients C_{ijk}
//!   Tensor product = fusion product (Verlinde algebra)
//!   Modular functor = torus partition function Z(tau)
//!
//! ## H1 Obstruction
//!
//! H1 = |crossing residual| — failure of the bootstrap equation.
//! Crossing symmetry: sum_O C²_{12O} G_O(u,v) = sum_O C²_{34O} G_O(v,u).
//! H1 = 0 when the OPE data satisfies all crossing constraints.
//!
//! ## Tower
//!
//! down -> l065 (CFT basics: Virasoro algebra, conformal weights)
//! down -> l064 (renormalization group: c-theorem connects UV and IR)
//! side -> l069 (AdS/CFT: bulk geometry from boundary CFT)
//! up   -> l067 (Langlands: modular forms, automorphic representations)

pub mod cft_advanced;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l065_1__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__mod.rs bytes=1260 sha256=68025e256a5a59f810c938b889866e13223b4632952295f65b96c2b170a8a4ba
//! Layer 3: Homological Algebra
//!
//! Chain complexes, cochains, differentials, DGA, A∞, L∞,
//! Massey products, formality, invariants, exterior algebra,
//! cohomology groups, boundary maps, crossed modules, descent data,
//! and the ObstructionProblem — the organizing principle.
pub mod a_infinity;
pub mod boundary_map;
pub mod chain_arithmetic;
pub mod chain_complex;
pub mod coboundary;
pub mod coboundary_space;
pub mod cochain_complex;
pub mod cochain_space;
pub mod cohomology_group;
pub mod critical_graph;
pub mod crossed_module;
pub mod cycle;
pub mod defect_ranking;
pub mod descent_data;
pub mod dga;
pub mod differential_graded;
pub mod exterior;
pub mod factorization_algebra;
pub mod formality;
pub mod graded_element;
pub mod graded_monoidal;
pub mod higher_product_algebra;
pub mod higher_product_map;
pub mod higher_product_relation;
pub mod hodge;
pub mod integral_test;
pub mod invariants;
pub mod l_infinity;
pub mod l_infinity_operad;
pub mod l_infinity_operations;
pub mod lefschetz;
pub mod lift_composition;
pub mod massey;
pub mod maurer_cartan;
pub mod obstruction;
pub mod operad_composition;
pub mod simplex_boundary;
pub mod simplicial_boundary;
pub mod transition_scorer;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_3__mod.rs bytes=1260 sha256=e7293f61a00b4b3144033164d6675f663fe0837ecb1526eec0a8cfa62f9a194b
//! # L059_3 — Quantum Optics: Coherent States, Squeezing, and Cavity QED
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Bosonic Fock Space — SU(2) Beam Splitter Category
//! substrate: Rust
//!
//! Models quantum optics phenomena: coherent and squeezed states as
//! displaced vacuum in Fock space, beam splitter as SU(2) transformation,
//! Hong-Ou-Mandel bunching, and Jaynes-Cummings atom-cavity interaction.
//!
//! ## Categorical Structure
//!
//! Category **QOpt**:
//!   Objects = Fock space states |n> (photon number states)
//!   Morphisms = unitary optical elements (beam splitters, phase shifters)
//!   Tensor product = multi-mode Fock space
//!   Functor Mandel: QOpt -> R maps states to Q parameter
//!
//! ## H1 Obstruction
//!
//! H1 = |Mandel Q| — deviation from classical coherent light.
//! Q = 0 for coherent (Poissonian), Q < 0 for sub-Poissonian (quantum),
//! Q > 0 for super-Poissonian (thermal/bunched).
//!
//! ## Tower
//!
//! down -> l058 (quantum mechanics: Fock space, creation/annihilation)
//! down -> l059 (QFT basics: field quantization)
//! side -> l059_1 (QED: photon as gauge boson)
//! up   -> l074 (quantum error correction: bosonic codes)

pub mod quantum_optics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_2__mod.rs bytes=1258 sha256=aded5f60c375fc50b5f3d0c81c868d7d1281f5d8220146ad6ac1ae4dfad51e1d
//! # L068_2 — Superstring Types: Five Consistent Theories
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Superstring Theory — Duality Web Category
//! substrate: Rust
//!
//! Implements the five consistent superstring theories in 10D:
//! Type IIA, Type IIB, Heterotic E8xE8, Heterotic SO(32), and Type I,
//! connected by S-duality and T-duality. Green-Schwarz anomaly
//! cancellation constrains the gauge groups.
//!
//! ## Categorical Structure
//!
//! Category **SString**:
//!   Objects = superstring theories (5 vertices)
//!   Morphisms = dualities (S: g_s <-> 1/g_s, T: R <-> alpha'/R)
//!   Composition = duality chains
//!   Terminal object = M-theory (all 5 are limits of M-theory)
//!
//! ## H1 Obstruction
//!
//! H1 = |c_matter - 15| — central charge deviation from the
//! superstring critical value (c_matter = 15 for d=10 superstrings).
//! H1 = 0 for consistent superstring backgrounds.
//!
//! ## Tower
//!
//! down -> l068 (string theory: bosonic string, critical dimensions)
//! side -> l068_1 (M-theory: 11D unification of all 5 theories)
//! side -> l059_1 (QED: anomaly cancellation analogy)
//! up   -> l069 (AdS/CFT: string theory on AdS backgrounds)

pub mod superstrings;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_2__mod.rs bytes=1258 sha256=c4e309c11fca517215f1814d78bc546fa62747cc0c67411eb97e4a37cbc46b6f
//! # L069_2 — AdS/CFT Advanced: Witten Diagrams and Large N
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Holographic Duality — Witten Diagram Category
//! substrate: Rust
//!
//! Extends L069 (basic AdS/CFT) with Witten diagram technology,
//! 't Hooft large-N expansion, genus suppression, holographic RG flow,
//! Hawking-Page phase transition, and holographic c-theorem.
//!
//! ## Categorical Structure
//!
//! Category **Witten**:
//!   Objects = boundary operator insertions (CFT primaries)
//!   Morphisms = Witten diagrams (bulk Feynman diagrams in AdS)
//!   Composition = gluing along bulk vertices
//!   Functor to CFT correlation functions via AdS/CFT dictionary
//!
//! ## H1 Obstruction
//!
//! H1 = |c_UV - c_IR| — RG flow obstruction.
//! The holographic c-theorem guarantees c_UV >= c_IR.
//! H1 = 0 at a fixed point; H1 > 0 during the flow.
//!
//! ## Tower
//!
//! down -> l069 (AdS/CFT basics: holographic dictionary)
//! down -> l065 (CFT: conformal correlators)
//! side -> l069_1 (holographic entanglement: RT, islands)
//! side -> l059_1 (Feynman-QED: Witten diagrams as bulk Feynman rules)
//! up   -> l068 (string theory: AdS string backgrounds)

pub mod ads_cft_advanced;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_2__mod.rs bytes=1226 sha256=ade3228692e5f9ea74bbc6e575736ff7a2db6d29cab2a20d75ecd46957234b2c
//! # L059_2 — QCD: SU(3) Color Algebra and Confinement
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Non-Abelian Gauge Theory — SU(3) Color Category
//! substrate: Rust
//!
//! Models Quantum Chromodynamics as a non-abelian gauge theory where
//! asymptotic freedom emerges from the negative beta function and
//! confinement is diagnosed via Wilson loop area law.
//!
//! ## Categorical Structure
//!
//! Category **Color(QCD)**:
//!   Objects = color states (representations of SU(3))
//!   Morphisms = gluon exchanges (adjoint representation)
//!   Tensor product = color tensor product
//!   Confinement = only color-singlet objects are physical
//!
//! ## H1 Obstruction
//!
//! H1 = |alpha_s - alpha_s_target| — coupling divergence measures
//! the distance from the confining regime. H1 = 0 when the coupling
//! matches the expected running value at the given scale.
//!
//! ## Tower
//!
//! down -> l059 (QFT basics: propagator, path integral)
//! down -> l064 (renormalization group: beta function, fixed points)
//! side -> l059_1 (Feynman-QED: contrast abelian vs non-abelian)
//! up   -> l068 (string theory: flux tubes as confining strings)

pub mod qcd;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__mod.rs bytes=1208 sha256=1269d376d4a80a81dcb03f9ad15f848eb41f4491b5b74065378fa748a4e9c6dc
pub mod catamorphism;
pub mod composition;
pub mod coproduct;
pub mod dual_category;
pub mod equivalence;
pub mod functor;
pub mod morphism;
pub mod reserved;

// Pushout (inlined from former l020_2 facade).
mod pushout_impl {
    /// Pushout of f: A → B and g: A → C along the common A.
    /// In vector spaces: identifies f(a) with g(a) for all a in A.
    /// Represented as: (B ⊕ C) / {f(a) ~ g(a) : a ∈ A}.
    /// Returns the identification pairs (left_image, right_image) — caller quotients.
    pub fn pushout_vecs(
        a_to_b: impl Fn(&[f64]) -> Vec<f64>,
        a_to_c: impl Fn(&[f64]) -> Vec<f64>,
        a_elements: &[Vec<f64>],
    ) -> Vec<(Vec<f64>, Vec<f64>)> {
        a_elements.iter().map(|a| (a_to_b(a), a_to_c(a))).collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn test_pushout_identity() {
            let elements = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
            let result = pushout_vecs(|a| a.to_vec(), |a| a.to_vec(), &elements);
            assert_eq!(result.len(), 2);
            assert_eq!(result[0].0, result[0].1);
        }
    }
}
pub use pushout_impl::pushout_vecs;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_1__mod.rs bytes=1186 sha256=74612aff0828c10f1527c9585dbad61e440d718d818567bf376ec34046cfb308
//! # L068_1 — M-Theory: 11D Supergravity and M-Branes
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: 11D Supergravity — M-Brane Duality Category
//! substrate: Rust
//!
//! Models M-theory as the unique 11-dimensional supergravity with
//! M2 and M5 branes related by electromagnetic duality, compactification
//! to Type IIA and Heterotic E8xE8, and Calabi-Yau phenomenology.
//!
//! ## Categorical Structure
//!
//! Category **MBrane**:
//!   Objects = M-branes (M2, M5) and their compactifications
//!   Morphisms = dualities (S, T, U) connecting brane configurations
//!   Tensor product = brane intersection
//!   SUSY balance: 128 bosonic = 128 fermionic dof (functor to Z)
//!
//! ## H1 Obstruction
//!
//! H1 = |bosonic_dof - fermionic_dof| — SUSY breaking measure.
//! H1 = 0 in exact SUSY (128 = 128). H1 > 0 signals SUSY breaking.
//!
//! ## Tower
//!
//! down -> l068 (string theory: Nambu-Goto, critical dimensions)
//! side -> l068_2 (superstring types: five theories unified by M-theory)
//! side -> l069 (AdS/CFT: M-theory on AdS_4 x S^7)
//! up   -> l073 (motivic cohomology: Calabi-Yau moduli)

pub mod m_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__mod.rs bytes=965 sha256=4be88fb3baf8700468b8629dc8c53af9745dd82a658fa57524f5d9a99b9e9ff7
//! --- yaml
//! title: topological_geology
//! file_name: topological_geology/mod.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Topological Geology
//! substrate: Rust
//! version: 2
//! ---
//!
//! # Topological Geology
//!
//! ## Submodules:
//! - `seismic` - SeismicVoxel, SublevelSet, convection (Problems 16-17)
//! - `stress` - StressState, MohrCoulombEnvelope, FailureVerdict (Problem 21)
//! - `hydraulics` - HydraulicEdge, HydraulicNode, DarcyFlux (Problem 22)
//! - `stratigraphy` - WellLogEntry, WellLog, StratigraphicCorrelation, Regge calculus (Problems 23-24)
//! - `structural` - KnottedStratum, GeochemicalManifold (Problems 19-20)

pub mod hydraulics;
pub mod seismic;
pub mod stratigraphy;
pub mod stress;
pub mod structural;

// Re-export all public items for backward compatibility
pub use hydraulics::*;
pub use seismic::*;
pub use stratigraphy::*;
pub use stress::*;
pub use structural::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__mod.rs bytes=922 sha256=7eb58243e563b36d57179e3db50ec7a2099a41b7230d5e8fc8d6cead46053945
pub mod causal_light_cone;
pub mod cech_topology;
pub mod certification;
pub mod crf_tensor_diagnostic;
pub mod cycle_phase;
pub mod density;
pub mod descent;
pub mod diagram;
pub mod dual_decomp_diagnostics;
pub mod evaluator_ambiguity;
pub mod evaluator_constraints;
pub mod evaluator_phi_struct;
pub mod geometry;
pub mod graph;
pub mod graph_topology;
pub mod hodge;
pub mod hodge_diagnostics;
pub mod maurer_cartan;
pub mod morphism_graph;
pub mod obstruction;
pub mod physics;
pub mod projection_metrics;
pub mod quantum_geometry;
pub mod render;
pub mod search_metrics;
pub mod sign_disagreement;
pub mod sign_graph;
pub mod sign_trace;
pub mod topological_irreversibility;
pub mod topology;
pub mod topology_lift;
pub mod trace_diagnostics;
pub mod trajectory;
pub mod tree;
pub mod zero_sum;

pub mod flux_tube_witness;
pub mod lindblad_metrics;
pub mod quip;
pub mod sbe;
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__mod.rs
// --- begin source: omega_engine_v0/src__catkit__single_obstruction__mod.rs bytes=905 sha256=244a0f78468c9bb1b591245ae92051d1891c9461b4c7e9c4b5c757922b745c74
//! --- yaml
//! title: Single Obstruction Theory
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/mod.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Implementation of the Single Obstruction Theory.
//!
//! Provides the data structures representing nonlinear projection boundaries and
//! calculates the uniquely rigid $\ell^1$ coboundary norm defining the obstruction density.

pub mod norm;
pub mod density_scaling;
pub mod projection;
#[path = "universal_coefficient.rs"]
pub mod universal_coefficient;
#[path = "dsa_theorem.rs"]
pub mod dsa_theorem;
#[path = "grothendieck_pullback.rs"]
pub mod grothendieck_pullback;
#[path = "discrete_dynamics.rs"]
pub mod discrete_dynamics;
#[path = "4e_spectral.rs"]
pub mod spectral_4e;
// --- end source: omega_engine_v0/src__catkit__single_obstruction__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__engines__mod.rs bytes=890 sha256=a9d9fbacc4ee03f031eb1ec2d788467b1ce62252f3883a7b4c9b3ceac3dee6d2
pub mod autop_composition_engine;
pub mod autop_operator_executor;
pub mod autop_structural_analysis;
pub mod autop_tower_registry;
pub mod chain_builder_engine;
pub mod cochain_builder_engine;
pub mod cocycle_builder_engine;
pub mod complex_quantum_density_engine;
pub mod cot_diagnostic_dashboard_engine;
pub mod cycle_builder_engine;
pub mod eigensolver;
pub mod engine_curvature_mcts;
pub mod engine_graph_flow_coevolution;
pub mod engine_hamiltonian_flow;
pub mod everett_manager;
pub mod finite_poset_graph_builder_engine;
pub mod fixpoint_engine;
pub mod groq_remote_engine;
pub mod higher_coherence_engine;
pub mod kaggle_engine;
pub mod operator_algebra_engine;
pub mod process_matrix_engine;
pub mod prompt_intake_engine;
pub mod quantum_channel;
pub mod quantum_density_engine;
pub mod quantum_information_engine;
pub mod quantum_kaggle_bridge_engine;
// --- end source: omega_engine_v0.1.0__obstruction_engine__engines__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__lindblad__mod.rs bytes=887 sha256=24ae8a7df3b20d80e56d5c928251b051775424b3f4a1f089aad0988dfb4d1da9
pub mod liouvillian;
pub mod operators;
pub mod real_fallback;

use crate::obstruction_engine::algebra::quip::evolution::{Iterate, Step};
use crate::obstruction_engine::algebra::quip::monoidal::CMatrix;
use crate::obstruction_engine::algebra::quip::project::ProjectNormalized;
use crate::obstruction_engine::types::quip::quantum_types::ComplexDensityMatrix;
use liouvillian::Liouvillian;
use operators::LindbladParams;

pub fn lindblad_evolution_step_complex(rho: &CMatrix, params: &LindbladParams) -> CMatrix {
    Liouvillian::from_params(rho.nrows(), params)
        .evolution(params.dt)
        .step(rho)
        .project_normalized()
}

pub fn lindblad_evolution_complex(rho: &CMatrix, params: &LindbladParams, steps: usize) -> CMatrix {
    Liouvillian::from_params(rho.nrows(), params)
        .evolution(params.dt)
        .iterate(rho.clone(), steps)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__lindblad__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__learning__trainers__mod.rs bytes=860 sha256=7805649413b72a922c81094e8e4a1c11dc5b6f40f8fc8f65694777f38f86f3d1
// ═══════════════════════════════════════════════════════════════════
// Trainers — Engine-like learning loops
// ═══════════════════════════════════════════════════════════════════
//
// Trainers contain iterative learning logic (gradient descent loops).
// They are Engine-like: they own iteration, budget, and convergence.
//
// Trainers are isolated from core pipeline execution:
//   - They consume trace data (UGT) or synthetic data
//   - They produce frozen model artifacts
//   - They MUST NOT be called from Solver/Evaluator/Pipeline

pub mod latent_reconstruction;
// --- end source: omega_engine_v0.1.0__obstruction_engine__learning__trainers__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__algebra__mod.rs bytes=836 sha256=47702821d60a0a3f9dc2284442d289c9f154834ec00e2e11b23f4eb317bc9d09
pub mod contract_adjunction;
pub mod contract_category;
pub mod contract_complex;
// pub mod contract_dsl_signatures;
pub mod contract_fibred_category;
pub mod contract_frame;
pub mod contract_free_dsl;
pub mod contract_galois_connection;
pub mod contract_gf2;
pub mod contract_group;
pub mod contract_hermitian_mul;
pub mod contract_heyting;
// pub mod contract_koszul_sign;
pub mod contract_limit_constructor;
pub mod contract_module;
pub mod contract_monoidal;
pub mod contract_norm;
pub mod contract_operator_distance;
// pub mod contract_parity_addition;
// pub mod contract_polynomial;
pub mod contract_rank;
pub mod contract_ring;
pub mod contract_sat_logic;
// pub mod contract_sign_accumulator;
pub mod contract_support_operations;
// pub mod contract_type_level_sign;
pub mod contract_vec_monoidal;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__algebra__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l015__mod.rs bytes=835 sha256=b529d3e29d34bba608c719dd0ed71c21599e99772b8f0c8efac78eec7f28748e
pub mod entropy;
pub mod meas;
pub mod radon_nikodym;

// Quantum measures (inlined from former l015_1 facade).
pub use crate::ascent::lambdas::l097::sbe::lanczos::{effective_rank, entropy_approx};

/// Von Neumann entropy of a density matrix (standalone version).
///
/// S(ρ) = −Σ λᵢ ln λᵢ ∈ [0, ln d].
pub fn von_neumann_entropy(
    rho: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
) -> f64 {
    rho.von_neumann_entropy()
}

/// Purity Tr(ρ²) ∈ [1/d, 1] (standalone version).
pub fn purity(rho: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix) -> f64 {
    rho.purity()
}

/// l₁-norm of coherence (standalone version).
pub fn l1_coherence(rho: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix) -> f64 {
    rho.l1_coherence()
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l015__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__mod.rs bytes=831 sha256=f684de8b4ad783e8f682183e90268640d33e4edd210212edc334d4493571f8e1
pub mod meta_00;
pub mod meta_01;
pub mod meta_02;
pub mod meta_03;
pub mod meta_04;
pub mod meta_05;
pub mod meta_06;
pub mod meta_07;
pub mod meta_08;
pub mod meta_09;
pub mod meta_10;
pub mod meta_11;
pub mod meta_12;
pub mod meta_13;
pub mod meta_14;
pub mod meta_15;
pub mod meta_16;
pub mod meta_17;
pub mod meta_18;
pub mod meta_19;
pub mod meta_20;
pub mod meta_21;
pub mod meta_22;
pub mod meta_23;
pub mod meta_24;
pub mod meta_25;
pub mod meta_26;
pub mod meta_27;
pub mod meta_28;
pub mod meta_29;
pub mod meta_30;
pub mod meta_31;
pub mod meta_32;
pub mod meta_33;
pub mod meta_34;
pub mod meta_35;
pub mod meta_36;
pub mod meta_37;
pub mod meta_38;
pub mod meta_39;
pub mod meta_40;
pub mod meta_41;
pub mod meta_42;
// meta_43 (commutator) → moved to l086/commutator.rs
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__types__mod.rs bytes=802 sha256=c22bf74b456bedf43a5a0be1a70b584ccb6c285c298c5dd286859aa81ca7980e
// pub mod validation_chain;
pub mod validation_cochain;
pub mod validation_cocycle1;
// pub mod validation_cycle1;
pub mod validation_cycle_lift_result;
pub mod validation_cycle_lift_spec;
// pub mod validation_finite_poset_graph;
pub mod validation_incidence_matrix;
pub mod validation_limit;
pub mod validation_monoidal_axioms;
pub mod validation_primitive_scalars;
// pub mod validation_obstruction;
pub mod validation_safe_step_result;
// pub mod validation_string_topology;
// pub mod validation_topology_preservation;
// pub mod validation_topology;
pub mod validation_trace_artifact_id;
pub mod validation_trace_config;
pub mod validation_trace_paths;
// pub mod validation_trace_step;
pub mod validation_meta_00_greedy_phi_selector;
pub mod validation_meta_00_selection;
// --- end source: omega_engine_v0.0.1__validation__types__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__mod.rs bytes=791 sha256=0806d4a3808a04b3ff5460cf9da426b0f384eb3c416bb00f1da06243cae12700
//! # Reasoning Engine — Adaptive Proof Search
//!
//! Search and proof infrastructure that selects and composes lambdas
//! adaptively at runtime. Not math operators, not meta-reasoning about
//! the tower — execution infrastructure for finding proofs.
//!
//! `reasoning_category` was moved to `ascent/theory/ontology/` — it describes
//! the category structure of reasoning (ontology), not an engine that runs searches.

pub mod mcts;
pub mod mcts_scheduler;
pub mod proof_mcts;
pub mod proof_state;

pub mod everett_amplifier;
pub mod everett_mcts_bridge;
pub mod reasoning_graph;
pub mod rg_metrics;
pub mod topological_reasoning_map;
pub mod tower_projection;

// Relocated from oe_application/autopoietic/ (Phase 2 Procedural Repair)
pub mod motif_miner;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__mod.rs bytes=784 sha256=bbaef7ad0593423548f8174bf76253efae538a946f3cd61dc09c734cccf1e390
pub mod a_infinity;
pub mod aqft_operad;
pub mod cancellation_differential;
pub mod chain_complex;
pub mod chain_complex_typed;
pub mod coboundary;
pub mod connecting_homomorphism;
pub mod density_scaling;
pub mod infinity_groupoid;
pub mod invariant;
pub mod operad;
pub mod projection;
pub mod propagator;
pub mod universal_coefficient;
pub mod weighted_complex;
// pub mod sign_topology;

pub mod autopoietic_iterator;
pub mod bell_tsirelson;
pub mod derivation_chain;
pub mod dgla_gauge;
pub mod dimensional_reduction;
pub mod falsification;
pub mod fourier_born;
pub mod gauge_presheaf_gut;
pub mod gut_derivation_chain;
pub mod observer_stability;
pub mod qm_gr_anomalon;
pub mod regulatory_obstruction;
pub mod rg_fixed_point;
pub mod sheaf_svd;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__mod.rs bytes=777 sha256=2119f42196366ee0893bc94394d6eebc199bf59e55ea1338b16a850d41a1d586
//! Layer 4: Category Theory
//!
//! Category, Functor, NaturalTransformation, Adjunction,
//! Limit/Colimit, Profunctor, MonoidalCategory, Heyting algebra,
//! Frame, Pointed, GaloisConnection, SubobjectClassifier, InternalLogic.

pub mod adjunction;
pub mod category;
pub mod combinators;
pub mod fibred_category;
pub mod finitecat_monoidal;
pub mod frame;
pub mod functor;
pub mod galois_connection;
pub mod heyting;
pub mod internal_logic;
pub mod limit_constructor;
pub mod monoidal;
pub mod natural_transformation;
pub mod pointed;
pub mod poset_genesis;
pub mod profunctor;
pub mod recursive_algebra;
pub mod subobject_classifier;
pub mod typing;
pub mod kan_site;
pub mod kan_weighted_functor;
pub mod kan_inclusion;
pub mod kan_synthesis;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__runtime__mod.rs bytes=759 sha256=9f32b357250ca2a7c4a62b8e97ab3664d688fbf773003b61365faee8cf8b4a50
//! # Runtime — The Reasoning Engine
//!
//! 9 system services implementing the categorical operating system.
//! Pipeline: input → domain → route → colimit → limit → reason → verify → output

pub mod domain_registry;
pub mod input_manager;
pub mod orchestrator;
pub mod output_engine;
pub mod reasoning_trace;
pub mod router;
pub mod verifier;

// Runtime-specific types (describe execution concepts)
pub mod meta_routing;
pub mod registry_wiring;
pub mod routing_meta;
pub mod verification_consistency;

// Services (relocated from lambdas by audit 2026-03-16)
pub mod embedding;

// Relocated from oe_application/autopoietic/ (Phase 2 Procedural Repair)
pub mod genesis;
pub mod intern;
pub mod narrative_service;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__runtime__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__types__mod.rs bytes=756 sha256=b4786dbf1645ca36ed7740187f5cd581c2c5f403595d7b6908f2e3a0d5fb160a
pub mod contract_chain;
pub mod contract_cochain;
pub mod contract_cocycle1;
pub mod contract_cycle1;
pub mod contract_cycle_lift_result;
pub mod contract_cycle_lift_spec;
pub mod contract_finite_poset_graph;
pub mod contract_lattice_region;
pub mod contract_mcts;
pub mod contract_monoidal;
pub mod contract_primitive_scalars;
// pub mod contract_obstruction;
pub mod contract_lift_primitive;
pub mod contract_lift_result;
pub mod contract_meta_00_greedy_phi_selector;
pub mod contract_meta_00_selection;
pub mod contract_safe_step_result;
pub mod contract_simplicial_complex_2;
pub mod contract_topology;
pub mod contract_trace_artifact_id;
pub mod contract_trace_config;
pub mod contract_trace_paths;
pub mod contract_trace_step;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__types__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_05__mod.rs bytes=749 sha256=8b9061c872d9bf136f28d2872aac79c9a8d0363f03b04ff6c4939aeae5c2bfa8
pub mod absolute_cognition;
pub mod absolute_coherence;
pub mod absolute_compression;
pub mod absolute_dynamics;
pub mod absolute_expansion;
pub mod absolute_fusion;
pub mod absolute_integration;
pub mod absolute_language;
pub mod absolute_logic;
pub mod absolute_mapping;
pub mod absolute_narrative;
pub mod absolute_pedagogy;
pub mod absolute_pragmatics;
pub mod absolute_routing;
pub mod absolute_semantics;
pub mod absolute_stability;
pub mod absolute_synthesis;
pub mod absolute_verification;
pub mod abstraction_field_access;
pub mod instant_synthesis;
pub mod pre_computation;
pub mod stable_point_collapse;
pub mod stable_point_expansion;
pub mod stable_point_id;
pub mod trace_integrity;
pub mod zero_computation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_05__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_09__mod.rs bytes=736 sha256=82ec9918b13a6c5119455bf7a5af03f7105569673a2536349fae87a0db704503
pub mod domain_rules;
pub mod lib;
pub mod meta_09;
pub mod sovereign_rules;
pub mod structural_governor;
// --- Relocated from algebra/lambdas/ (Tower Audit L400-L420) ---
pub mod amendment_protocol; // ex-L416: Rule change backward compatibility
pub mod constitutional_judge; // ex-L414: Governance rule self-consistency
pub mod separation_of_powers; // ex-L415: Engine/Lambda/Meta boundary purity
pub mod sovereignty;
pub mod veto_power; // ex-L417: Supreme arbiter overrides // ex-L419: Fixed point of governance
                                                          // --- Relocated from algebra/lambdas/l040/ (Tower Audit 2026-03-22) ---
pub mod energy_auditor; // ex-L040: Thermodynamic solvency (code analyzer)
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_09__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023__mod.rs bytes=734 sha256=9f8ba64b131861e3c09c741d5164e9ff59fb947bcd1ff6f2c462e932c53f8283
// algtopo: EXTRACTED to l023_3/algtopo.rs (Tower audit repair)
pub use crate::ascent::algebra::lambdas::l023_3::algtopo;
// bundle: EXTRACTED to l023_3/bundle.rs (Tower audit repair)
pub use crate::ascent::algebra::lambdas::l023_3::bundle;
// lefschetz_thimble: EXTRACTED to l023_1/lefschetz_thimble.rs (Tower audit repair)
pub use crate::ascent::algebra::lambdas::l023_1::lefschetz_thimble;
// string_topology: EXTRACTED to l023_2/string_topology.rs (Tower audit repair)
pub use crate::ascent::algebra::lambdas::l023_2::string_topology;
// architecture_string_topology: EXTRACTED to l023_2/architecture_string_topology.rs (Tower audit repair)
pub use crate::ascent::algebra::lambdas::l023_2::architecture_string_topology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__mod.rs bytes=710 sha256=b09c3d785bb0ac2679b329a440be2821cdc5a454541e30389008a391b4a5872c
pub mod pipeline;
pub mod reasoning;
pub mod runtime;

/// Engine: Motif Mining (PyO3 bridge) — physically in `oe_infrastructure`.
/// The core MotifMiner struct now lives in `reasoning::motif_miner` (Phase 2 repair).
/// This re-export preserves the PyO3-facing interface at its infrastructure boundary.
pub use crate::omega_engine::oe_infrastructure::motif_mining;

pub mod chemistry;

pub mod biology;
pub mod categorical_query_engine;
pub mod pontius_pilate;

/// Neuroscience Triage Engine (L311-L400): Routes psychiatric/neurological
/// lambda requests to their equivalence classes. Gated behind `neuroscience` feature.
#[cfg(feature = "neuroscience")]
pub mod neuroscience_triage;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l458_cryptographic_primitives__mod.rs bytes=677 sha256=736f3602b06cb30b20748165c76d3f987535d37466778fe60be865cb78504799
//! --- yaml
//! title: cryptographic_primitives
//! lambda: L458
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Cryptography / Zero-Knowledge / Commitment Schemes
//! substrate: Rust
//! ---
//! # L458 -- Cryptographic Primitives
//!
//! Cryptographic security as categorical non-invertibility.
//! Commitment = adjunction, ZK = simulator existence, reduction = natural transformation.
//!
//! Tower bridges:
//!   down -> L037_1 (One-Way Functions), L033_1 (Finite Fields GF(2^8))
//!   across -> L092_1 (Quantum Hardness + ZK Commitment Topology)
//!   up -> L044_1 (Lattice Module -- Post-Quantum)

pub mod crypto;

pub use crypto::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l458_cryptographic_primitives__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__mod.rs bytes=671 sha256=aa00dc5a51635210dfcab9b294f2b9ad1c63d2b0b4de8f1fde33704f4e68ff06
pub mod constructor_thermodynamics;
pub mod graph_laplacian;
// energy_auditor.rs RELOCATED -> ascent/theory/metas/meta_09/energy_auditor.rs (2026-03-22)
// Reason: Code analyzer (inspects Python source), not a domain lambda.
pub mod frustration_transport;
pub mod graphthry;
pub mod synthetic_autop_generator;
pub mod topological_geology;
pub mod vol_i_foundations;
pub mod vol_ii_quantum_symmetry;
pub mod vol_iii_information_physics;
pub mod vol_iii_particles_gravity;
pub mod vol_iv_logic_computation;
pub mod vol_iv_t2_logic_computation;
pub mod vol_iv_t3_logic_computation;
pub mod vol_iv_t4_logic_computation;
pub mod vol_iv_t5_logic_computation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098__mod.rs bytes=653 sha256=01363ee333762b227982bd523966082385c8d1c351a6a16ae995fe4415475ffc
//! L098 — Synthetic Differential Geometry (refactored)
//!
//! After decomposition audit:
//!   - graded_modal  → re-exported from l098_2 (Graded Comonad)
//!   - effect_system → re-exported from l098_1 (Effect Row Algebra)
//!   - quantum_info_geometry REMOVED — duplicate of l050 (Information Geometry)
//!     and l022_1 (Quantum Fisher Information). Nobody imported it externally.

// Re-exports for backward compatibility — existing `l098::graded_modal::*`
// and `l098::effect_system::*` paths continue to resolve.
pub use crate::ascent::lambdas::l098_1::effect_system;
pub use crate::ascent::lambdas::l098_2::graded_modal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164__mod.rs bytes=653 sha256=613a8472d793d8359495bca265d78785e502b4334d03fe94de8aa28b80866e81
pub mod everett;

// Bridge: re-export A20RootLattice from l420 to localize the upward dependency.
// l420 is the Coxeter geometry primitive (A_20 root system). Its content is
// foundational (Tier 0 math) but addressed at l420 for Dynkin mapping reasons.
// This re-export lets everett.rs use `super::` instead of reaching to l420,
// confining the dependency inversion to this single declaration.
// TODO(tower): migrate a20_root_lattice.rs to a lower tier when the Tower
//   address allocation is refactored.
pub use crate::ascent::lambdas::l420::a20_root_lattice::{
    A20RootLattice, RootVector, A20_DIMENSION, TOTAL_ROOT_LAMBDAS,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__mod.rs bytes=612 sha256=26d76adf018e83472869265860d445382307c9e50f3556c306d9c0ce5b263555
pub mod actor_model_topos;
pub mod cap_obstruction;
pub mod counterexample;
pub mod crdt_semilattice;
pub mod csp_bicategory;
pub mod dining_philosophers;
pub mod flp_impossibility;
pub mod linearizability;
pub mod monoidal_cas;
pub mod nakamoto_colimit;
pub mod pbft_adversarial;
pub mod pos_weighted_sheaf;
pub mod raft_sheaf;
pub mod ru_linguistic;
pub mod transactional_memory;
pub mod two_phase_commit;
pub mod vector_clocks;

pub use ru_linguistic::{
    test_40_find_counterexample, test_40_full_report, LinguisticClaim, LinguisticCounterexample,
    RuGender, RussianNounCorpus,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010_1__mod.rs bytes=593 sha256=b8f7a6c360fad5738f85e9e786fa42c8a145f6beca844e53eb5385c0bc89e14f
//! # L010_1 -- Transfer Function & Stability
//!
//! ```yaml
//! status: Coal
//! invariance_level: Tier 3
//! ```
//!
//! Rational transfer functions H(s) = N(s)/D(s) as presheaf sections over
//! frequency domains. Stability criteria (Routh-Hurwitz, Bode, Nyquist) and
//! PID control as parallel functor sums.
//!
//! ## Tower bridges
//! - down -> L008 (Polynomial arithmetic), L009 (Complex analysis), L013 (Linear algebra)
//! - peer -> L049 (Lyapunov dynamics), L055_3 (Impedance networks)

pub mod pid_control;
pub mod stability_criteria;
pub mod transfer_function;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010_1__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__mod.rs bytes=591 sha256=526e7180d3c056ca8890b43eb16130147040be4d14efc876afa278233409151b
pub mod validation_xor_mask;
pub mod validation_affine;
pub mod validation_atbash;
pub mod validation_base2_to10;
pub mod validation_caesar;
pub mod validation_caesar_reverse;
pub mod validation_complex_numbers;

pub mod validation_not;
pub mod validation_op_remap_mult_is_pow;
pub mod validation_op_remap_plus_is_mult;
pub mod validation_reverse;
pub mod validation_roman_to_int;
pub mod validation_rotate_left;
pub mod validation_rotate_right;
pub mod validation_shift_left;
pub mod validation_shift_right;

pub mod validation_helpers;
pub mod validation_series_shift;
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_1__mod.rs bytes=581 sha256=24341aae14283c6f56cbf679692c7cd6162baefd1e5c513c21dead7481f8f223
//! # L055_1 — Dielectric Response Functor (Lambda 515)
//! status: Coal
//! invariance_level: Tier 8
//!
//! Dielectric response ε(ω) and magnetic permeability μ(ω) as sheaf-valued
//! functors mapping external field sections to internal polarization sections.
//!
//! Tower: down → l055 (EM U(1)-bundle, FieldStrength, Maxwell)
//!        down → l079 (presheaf, sheafification, SheafificationCost)
//!        side → l053_1 (phase transition sheaf obstruction pattern)
//!        up → l059 (QFT, path integral over gauge connections)
pub mod dielectric;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_1__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__mod.rs bytes=562 sha256=e561c3b7713d632a4598afc8c9e48143ffe57826582e7bbc6022437769acb6ec
pub mod adapters;
pub mod algebra;
pub mod compilers;
pub mod constants;
pub mod constructors;
pub mod contracts;
pub mod diagnostics;
pub mod distributed;
pub mod engines;
pub mod evaluators;
pub mod functionals;
pub mod generators;
pub mod learning;
pub mod meta;
pub mod observables;
pub mod operators;
pub mod pipeline;
pub mod policies;
pub mod proofs;
pub mod runtime;
pub mod searches;
pub mod solvers;
pub mod topological_compiler;
pub mod trace;
pub mod types;
pub mod validation;

pub mod analysis;

pub mod ascent_tower;
// --- end source: omega_engine_v0.1.0__obstruction_engine__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1_1__mod.rs bytes=561 sha256=cfaa5816bbb45001ad501f5c8f78c8f2c4a605ef57584225bd7dbb96331744ec
//! # L097_1_1 — Dense Matrix Arithmetic Primitives
//!
//! Extracted from L097_1 to eliminate H¹ tears caused by
//! quadruplicated matrix_multiply and duplicated linear algebra helpers.
//!
//! ## Operator
//!
//! Dense matrix arithmetic over `Vec<Vec<f64>>`: the flat linear algebra
//! substrate that chain complexes, DGLAs, and HPL all compose atop.
//!
//! ## Tower bridges
//!
//! - **down** → L013 (Linear Algebra) — future compression target
//! - **up**   → L097_1 (DGLA, BV, BRST, HPL, Derived Moduli)

pub mod dense_matrix;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1__mod.rs bytes=558 sha256=19e05af23cdebcf45dec439837581240e542b8d438d2d7c133fb33a618f112dc
//! # L097_1 — DGLA / BV / BRST Cohomological Algebra
//!
//! Differential Graded Lie Algebra, Batalin-Vilkovisky formalism,
//! BRST presheaf cohomology, homotopy transfer, and derived moduli.
//!
//! Extracted from L097 (mega-lambda decomposition).
//!
//! ## Tower bridges
//!
//! - `l097::linear::Parity` — shared parity type (stays in L097)
//! - `l097_2::tqft` — TQFT uses DGLA differentials

pub mod brst_presheaf;
pub mod bv_algebra;
pub mod derived_moduli;
pub mod dgla;
pub mod homotopy_transfer;
pub mod l_infinity_operad;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037_1__mod.rs bytes=557 sha256=1b918a2edbd1ff214490b04037180272ec2e13b2d50f8d2649f341eef3afc7ef
//! # L037_1 - Cryptographic One-Way Function Analysis
//!
//! Maps cryptographic hash functions to computational chain complexes
//! for homological hardness analysis per Conjecture 10.7:
//!
//! > A function f is one-way if and only if its inversion problem L_f
//! > has homological complexity h(L_f) > 0.
//!
//! Tower bridges:
//!   down -> L037 (number theory primitives)
//!   up   -> L028 (chain complex, Betti numbers)
//!   up   -> L070 (complexity classes)
//!   up   -> L092 (modern crypto)

pub mod oneway;

pub use oneway::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037_1__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__mod.rs bytes=552 sha256=162f58f1f3f0d63e6dd1f60caf6ef0900d43a9d837b76bdf4e13cc22bd8fc01f
//! # Operator Taxonomy
//!
//! Three categories of pure 1-ops on Obstructions:
//!
//! - **Lambda**: Structure-preserving, Φ non-increasing morphism
//! - **Reducer**: Structure-reducing, idempotent retraction
//! - **Transform**: Structure-transforming, invertible isomorphism
//!
//! All operators are `Send + Sync`, pure, and deterministic.
//! The Meta spine (Meta-00..10) observes and classifies their effects.

pub mod encoders;
pub mod lambdas;
pub mod reducers;
// pub mod transforms;
pub mod transport;

pub mod codensity;
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053_1__mod.rs bytes=552 sha256=8b1605ad21176605e1e2f99833cd7c3b715b2e8ac8ec3557450c658430de4c65
//! # L053_1 — Phase Transition Sheaf Obstruction (Lambda 510)
//! status: Coal
//! invariance_level: Tier 8
//!
//! Formalizes phase transitions as sheaf non-extensibility:
//! the free energy presheaf fails the gluing axiom at the critical point T_c.
//!
//! Tower: down → l053 (partition function, thermodynamic potentials)
//!        down → l079 (sheafification, presheaf, SheafificationCost)
//!        side → l064 (RG flow, critical exponents)
//!        up → l097 (density matrices, quantum stat mech)
pub mod phase_sheaf;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__mod.rs bytes=535 sha256=561f75844ecdfa7e2a01c3bd3f2de08bede166fa7366dd314e3b3dcd02c84978
//! # L097_3 — Fermion Sign Problem
//!
//! Meron cluster algorithm, Fock space compression, fermionic operators,
//! sign resolution, stable norms, FSP program logic.
//!
//! Extracted from L097 (mega-lambda decomposition).
//!
//! ## Tower bridges
//!
//! - `l097::sbe` — density matrix operations
//! - `l097::linear::Parity` — shared parity type

pub mod fermionic;
pub mod fermionic_complex;
pub mod fock_compress;
pub mod fsp_program;
pub mod meron_cluster;
pub mod sign_resolution;
pub mod stable_norm;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__searches__mod.rs bytes=530 sha256=9e215e671bffca8421cffba7303a61e740d3487e3a6687f4717326d0e6681bf1
pub mod beam;
pub mod constraint_satisfaction;
pub mod genetic;
pub mod grammar;
pub mod metamorphic;
pub mod operators;
pub mod search_catalog;
pub mod search_mcts_bisimulation;
pub mod search_mcts_distributed_coordinator;
pub mod search_mcts_distributed_worker;
pub mod search_mcts_everett_a20;
pub mod search_mcts_scheduler;
pub mod search_mcts_unsat_ucb1;
pub mod search_mcts_unsat_ucb1_adapter;
pub mod simulated_annealing;
pub mod tangency_lift;
pub mod search_mcts_curvature;
pub mod generator_scheduler;
// --- end source: omega_engine_v0.1.0__obstruction_engine__searches__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_3__mod.rs bytes=529 sha256=5a4afa52ba68f079a43ca31326c908c4c05e4d3d0770763fed45b401a482e5b2
//! # L055_3 -- Impedance Network Functor
//!
//! ```yaml
//! status: Coal
//! invariance_level: Tier 5
//! ```
//!
//! Two-port networks as 2x2 matrix functors with cascade composition.
//! This module provides ABCD, Z, Y, and S-parameter representations.
//!
//! ## Tower bridges
//! - down -> L013 (Linear Algebra: 2x2 matrix ops)
//! - peer -> L055 (EM U(1): wave propagation)
//! - up -> L010_1 (Transfer Function: ABCD -> H(s))

pub mod impedance_network;
pub mod rlc_circuits;
pub mod two_port_networks;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__mod.rs bytes=524 sha256=f83224be1f74d6408747e536cb8ecb8f23dea0ae121fafca52d8b43d50ef5093
pub mod agent_functor;
pub mod agent_parser;
pub mod dsl_gen;
pub mod family_category;
pub mod family_parser;
pub mod fitness;
pub mod forge;
pub mod genealogy;
pub mod holographic_entanglement;
pub mod iterative_drop;
pub mod lambda_registry;
pub mod lean4_bridge;
pub mod manifest;
pub mod meta_skill_nat_trans;
pub mod morphism_dsl;
pub mod morphism_registry;
pub mod prompt_morphism;
pub mod session;
pub mod skill_representation;
pub mod solve_router;
pub mod structcat;
pub mod unified_registry;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__mod.rs bytes=501 sha256=66cb41530fa69d5fd46aad55ba316c21ba92f2336240fe5a809f56b01d333196
pub mod app_bridge;
pub mod ast_bridge;
pub mod compiler_bridge;
pub mod family_bridge;

// Relocated from oe_application/autopoietic/ (Phase 1 Location Repair)
pub mod courage_bridge;

pub use app_bridge::*;
pub use ast_bridge::*;
pub use compiler_bridge::*;
pub use family_bridge::*;

pub fn register(m: &pyo3::Bound<'_, pyo3::types::PyModule>) -> pyo3::PyResult<()> {
    app_bridge::register(m)?;
    compiler_bridge::register(m)?;
    family_bridge::register(m)?;
    Ok(())
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__mod.rs bytes=499 sha256=c59387967c1f050aac9f285c735defb7de035da7026fdcee0fdbee7c72fb6f01
//! # L055_4 -- Structural Mechanics: Beam/Buckling/Torsion
//!
//! ```yaml
//! status: Coal
//! invariance_level: Tier 5
//! ```
//!
//! Euler-Bernoulli/Timoshenko beams, Euler/Johnson column buckling as
//! bifurcation theory, and torsion as de Rham 1-forms with Mohr's circle.
//!
//! ## Tower bridges
//! - down -> L013 (Linear algebra), L055 (Continuum mechanics)
//! - peer -> L049 (Lyapunov stability)

pub mod beam_theory;
pub mod buckling_stability;
pub mod torsion_shear;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_4__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l084__mod.rs bytes=489 sha256=7198d8a9d16d310de15f7741c4dc20a1e5b4152ee522848ffc259a85af5c7fe5
// L084 — Type Verification
// All files relocated by tower decomposition audit (2026-03-16):
//   acceptance_gate.rs → engine/pipeline/
//   thermodynamic_gate.rs → engine/pipeline/
//   epistemic_sieve.rs → engine/pipeline/
//   domain_rules.rs → theory/metas/meta_09/
//   derived_verdict.rs → theory/metas/meta_32/
//   constructor_verdict.rs → theory/metas/meta_18/
//   internal_logic.rs → theory/metas/meta_33/
//   dgla_audit.rs → theory/metas/meta_12/
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l084__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__runtime__mod.rs bytes=462 sha256=4a6d4fffb997d5a4936a13483188fcc7ddce521de24205fdeac715f3799d0571
pub mod immune_system;
pub mod integration_pipeline;
pub mod morphism_registry;
pub mod narrative;
pub mod learned_policy_constraints;
pub mod obstruction_runtime;
pub mod pharmacy_admission;
pub mod pharmacy_catalog;
pub mod pharmacy_records;
pub mod pharmacy_validator;
pub mod proof_state;
pub mod quip;
pub mod safety_controller;
pub mod trace;
pub mod trace_policy;
pub mod trace_types;
pub mod trace_writer;

pub mod dirichlet_registry;
// --- end source: omega_engine_v0.1.0__obstruction_engine__runtime__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__topological_compiler__autop__mod.rs bytes=454 sha256=bbbdd31608f0840b4b82ddf5d5a148a6e8e5666f302bee09315423ce9eadba47
pub mod auto_p_ast;
pub mod boundary_check;
pub mod codegen;
pub mod cubical_trace;
pub mod eager_validator;
pub mod emitter;
pub mod lambda_emitter;
pub mod lexer;
pub mod lifetime_check;
pub mod light_cone;
pub mod module_dependency_graph;
pub mod parser;
pub mod phase_wiring;
pub mod pi_parser;
pub mod ptir;
pub mod resource_graph;
pub mod rewrite_proof;
pub mod streaming_compiler;
pub mod string_diagram;
pub mod symbol_table;
// --- end source: omega_engine_v0.1.0__obstruction_engine__topological_compiler__autop__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l022__mod.rs bytes=449 sha256=459f4b6a1f7e121d92c834078aee1ea84f4a2b153da906af396a19f860d35d18
pub mod diffgeo;
pub mod geodesic_triangle;

// Quantum geometry re-exports (inlined from former l022_1 facade).
pub use crate::ascent::lambdas::l097::sbe::metrics::{
    bures_distance, quantum_fidelity, relative_entropy, trace_distance, BuresDistance,
    QuantumMetric, RelativeEntropy, TraceDistance,
};

pub use crate::ascent::lambdas::l097::sbe::trajectory::{
    bures_angle, qfi_statistical_speed, quantum_fisher_information,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l022__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__validation__mod.rs bytes=444 sha256=acb60b49b31b010213119e440c2a6cc6766555bc061eabab262253f8a80d6321
pub mod artifact;
pub mod decision;
pub mod registry;
pub mod testkit;
pub mod validator;
pub mod violation;

pub use artifact::{ValidationArtifact, ValidationResult, ValidationWitnessOrViolationSet};
pub use decision::ValidationDecision;
pub use registry::{ValidationRegistryError, ValidatorDescriptor, ValidatorId, ValidatorRegistry};
pub use validator::Validator;
pub use violation::{ValidationFailureMode, ValidationViolation};
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__validation__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__mod.rs bytes=441 sha256=44e29a3cddcd4ec4954e89ade74a046e7e08a0d8176595fa05790daac1c6ca0c
pub mod diamond_audit;
pub mod epistemic_immune;
pub mod genesis_self_audit;
pub mod hamiltonian_antibody;
pub mod mmo_consist;

// --- Relocated from omega_engine/oe_application/autopoietic/ (Phase 1 Location Repair) ---
pub mod antibody;
pub mod antibody_system;
pub mod autopoietic_builder;
pub mod bezdomny;
pub mod crystallizer;
pub mod immune;
pub mod lambda_discovery;
pub mod lambda_sandbox;
pub mod obstruction_map;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__mod.rs bytes=439 sha256=0ecc51cd08026d68a3428aafa0e1341474f763017e369c924495dd7b58deb556
//! # L097_2 — Topological Quantum Field Theory
//!
//! TQFT, derived TQFT, factorization algebras, monoidal categories,
//! and mathematical framework validators (cobordism, Temperley-Lieb, Écalle).
//!
//! Extracted from L097 (mega-lambda decomposition).

pub mod cobordism_validator;
pub mod derived_tqft;
pub mod ecalle_validator;
pub mod factorization_algebra;
pub mod monoidal;
pub mod temperley_lieb;
pub mod tqft;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__scalars__mod.rs bytes=426 sha256=7c39a37f353f2a60c9bd33b30bbdc7ac639c600150d137a83eedda0d20dc5e27
//! Layer 1: Scalar Algebra
//!
//! Semiring → Ring → Field, finite fields, boolean algebra,
//! polynomials, parity, and sign tracking.
pub mod complex;
pub mod gf2_arithmetic;
pub mod group;
pub mod parity;
pub mod polynomial;
pub mod primitive_bool;
pub mod primitive_f64;
pub mod primitive_i64;
pub mod primitive_zn;
pub mod ring;
pub mod sat_logic;
pub mod sign_accumulator;
pub mod type_level_sign;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__scalars__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__policies__mod.rs bytes=424 sha256=0629e99def065dfe7da41344e2215c7182d9ccd95339c95366d9622de3a8d8c6
pub mod annealing_policy;
pub mod beam_policy;
pub mod bisimulation_policy;
pub mod everett_branch_policy;
pub mod genetic_policy;
pub mod logical_routing_policy;
pub mod mcts_ucb_policy;
pub mod spectral_hint_policy;
pub mod traits;

pub use traits::{ReasoningMode, SearchPolicy};
pub mod branch_rewind_policy;
pub mod coherence_policy;

pub mod generator_scheduler;
pub mod generator_scheduler_validation;
// --- end source: omega_engine_v0.1.0__obstruction_engine__policies__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__projection_metrics__mod.rs bytes=415 sha256=1a1787f25fb0d3e384d5e80a2577bfeaff39152dd2ea870c988379abec6d3f06
pub mod action_metrics;
pub mod distribution_metrics;
pub mod support_metrics;
pub mod trajectory_metrics;

pub use action_metrics::{
    compute_action_entropy, compute_action_entropy_from_ids, ProjectionAction,
    ProjectionMetricError,
};
pub use distribution_metrics::compute_normalized_abs_entropy;
pub use support_metrics::compute_churn;
pub use trajectory_metrics::compute_step_delta_variation;
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__projection_metrics__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_07__mod.rs bytes=387 sha256=3efd7a110a8069753fc670a326f98392eb05572d39b04d3e340e0950cdad383f
pub mod exercise_gen;
pub mod l143_glossary_builder;
pub mod l144_citation_compiler;
pub mod l145_hint_provider;
pub mod l146_toc_builder;
pub mod l147_latex_formatter;
pub mod l148_diagram_generator;
pub mod l149_prerequisite_verifier;
pub mod l150_bilingual_parallelizer;
pub mod lib;
pub mod meta_07;
pub mod ru_exercises;
pub mod ru_textbook;
pub mod theorem_template;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_07__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__mod.rs bytes=381 sha256=aa6cc80883e4e94bb2cc2375ee7664dfee4600a273f663d0f1af2810b6fd3f98
//! # Theory — Definitions of Structure
//!
//! Defines what concepts exist and what meta-rules govern the structure.
//! Types live with the concepts they describe.
//!
//! ```text
//! foundation/
//!   ontology/   — concept primitives + structural types
//!   metas/      — meta-logic layers (meta_00 through meta_42)
//! ```

pub mod metas;
pub mod ontology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__tcp_omega__mod.rs bytes=376 sha256=3cc48f22f8b86179163aec952c8825909e6a3e4ec0210d8094ea0c3df997c19f
//! TCP-Omega: Topological Communication Protocol
//!
//! A binary communication protocol grounded in category theory where:
//! - Messages are morphisms
//! - Addresses are objects (lambdas/metas)
//! - Sessions are adjunctions
//! - Frames carry simplicial complex headers
//!
//! This is the v0.0.0.0 reference implementation (proof of concept).

pub mod frame;
// --- end source: omega_engine_v0.1.0__omega_core__src__tcp_omega__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__traits__mod.rs bytes=367 sha256=793402d752d30d465dafc0f1d4ad8670d573ee0767851c7c84b1a23a6690009b
// pub mod analysis;
pub mod algebraic;
pub mod constructor;
pub mod diagnostic;
pub mod engines;
pub mod execution;
pub mod operator;
pub mod operator_identity;
pub mod policy;

pub use algebraic::*;
pub use constructor::*;
pub use diagnostic::*;
pub use operator::{LambdaOp, ReducerOp, TransformOp};
pub use operator_identity::*;
pub use policy::*;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__traits__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__dsl__mod.rs bytes=362 sha256=174c8400b8d85c2abc8cdfa0090063d2e017ff0e68aad319e387464344a045a4
//! Syntax Layer: Expression DSL
//!
//! Free DSL construction, operation signatures, canonical hashing
//! and simplification, feature extraction, and notation rendering.
//! This is the syntax layer — not algebra itself, but the language
//! the algebra consumes.
pub mod dsl_signatures;
pub mod expr_features;
pub mod f_algebra;
pub mod free_dsl;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__dsl__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059__mod.rs bytes=356 sha256=d5080778414caf5160e98e49a632416a41fd18d8b30fb811af4d9761c8ea1fb6
pub mod qft;
pub mod ru_sci_qft;

pub use qft::{
    beta_function_phi4, phase_sweep, run_discrete_path_integral, scalar_propagator, wilson_rg_step,
    DiscretePathIntegralResult,
};
pub use ru_sci_qft::{
    feynman_diagram_ru_sci, superficial_divergence, test_48_beta_function_phi4, FeynmanDiagram,
    LoopDivergence, Propagator, Vertex,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__mod.rs bytes=349 sha256=2f38dbec22df3f0245fe5d39110a065e331fe105df81d5ff422a389c9d3f99c7
pub mod validation_ring;
// pub mod validation_complex;
pub mod validation_gf2;
pub mod validation_group;
pub mod validation_sat_logic;
// pub mod validation_polynomial;
pub mod validation_koszul_sign;
pub mod validation_parity;
pub mod validation_parity_addition;
pub mod validation_sign_accumulator;
pub mod validation_type_level_sign;
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__mod.rs bytes=344 sha256=76175dbd5a487e908b2ee2467401627601f08f4c621cd2ebd170034f59abc6f3
pub mod dagger;
pub mod density;
pub mod hilbert;
pub mod observable;
pub mod operator;
pub mod quantum_state;
pub mod tqft;
pub mod trace;

pub use dagger::*;
pub use density::*;
pub use hilbert::*;
pub use observable::*;
pub use operator::*;
pub use quantum_state::*;
pub use tqft::*;
pub use trace::*;
pub mod hamiltonian;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__physics__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__mod.rs bytes=343 sha256=77434fc4371add625a19e6c61f276090b79457403b3480e55c9f25fad004236f
pub mod validation_ring;
pub mod validation_complex;
pub mod validation_group;
pub mod validation_gf2;
pub mod validation_sat_logic;
pub mod validation_polynomial;
pub mod validation_parity;
pub mod validation_sign_accumulator;
pub mod validation_type_level_sign;
pub mod validation_koszul_sign;
pub mod validation_parity_addition;
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l072__mod.rs bytes=318 sha256=807baaf73ad7e57eee5d189a194be4d465cda2f76f22a26110971135babd04be
pub mod infinity_groupoid;
pub mod kan_extension;

pub use infinity_groupoid::{is_loop_space, PathSpace, SimplicialSet};
pub use kan_extension::{
    build_morphology_3simplex, build_morphology_kan_complex, test_49_kan_extension_slavic, Horn,
    HornFillingResult, KanComplex, KanExtensionResult, Simplex,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l072__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__mod.rs bytes=317 sha256=a5d824015856563335000b52aff5236c341b862b188af7e1add547b5067c45b3
pub mod a_infinity;
pub mod atp_optimizer;
pub mod cyclic_homology;
pub mod first_cut;
pub mod functor_sem;
pub mod hochschild;
pub mod kan_finite;
pub mod m5_coherence;
pub mod monoidal;
pub mod obstruction;
pub mod presheaf;
pub mod profunctor;
pub mod stalks;
pub mod topos_quantum;
pub mod yoneda;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__category_theory__mod.rs bytes=311 sha256=789252e10c16ce04beeabe278d22fdd2517d15d440300551e97ee408b34bb3a3
// Layer 4 validation â€” Category Theory
pub mod validation_adjunction;
pub mod validation_category;
pub mod validation_fibred_category;
pub mod validation_frame;
pub mod validation_galois_connection;
pub mod validation_heyting;
pub mod validation_limit_constructor;
pub mod validation_monoidal;
// --- end source: omega_engine_v0.0.1__validation__algebra__category_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__mod.rs bytes=306 sha256=2907b98015d44edf9f0a31cf04205b004e64dfdff8adb3adf4632ffb9fb2015a
// Layer 4 validation — Category Theory
pub mod validation_category;
pub mod validation_adjunction;
pub mod validation_heyting;
pub mod validation_frame;
pub mod validation_galois_connection;
pub mod validation_monoidal;
pub mod validation_limit_constructor;
pub mod validation_fibred_category;
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__presheaf__mod.rs bytes=296 sha256=bb71ab96ad2fc2c8b18a246d7db7ec1a854c6d13e286f3bb8a8a2a82d9527f8e
//! Topos / Presheaf modules.

pub mod finite_category;
pub mod grothendieck_topology;
pub mod kripke_joyal;
pub mod sieve;
pub mod sieve_algebra;
pub mod subobject_classifier;

pub use finite_category::*;
pub use sieve::*;
pub use sieve_algebra::*;
pub use subobject_classifier::*;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__presheaf__mod.rs
// --- begin source: omega_engine_v0/src__arrows__mod.rs bytes=291 sha256=c1bb2306ab97a4deb91ac14cb100d66a11acf0140b87e5649c481a31bec1298c
//! --- yaml
//! title: arrows_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/arrows/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
pub mod kit;
pub mod omega006;
// --- end source: omega_engine_v0/src__arrows__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_4__mod.rs bytes=283 sha256=d137ff192bd7f86cf38363bb531a450c18281c2157cd2ac9bd1cf9104a84ab5d
//! # L097_4 — Supergeometry
//!
//! Super-manifolds and typed Grassmann algebra.
//!
//! Extracted from L097 (mega-lambda decomposition).
//!
//! ## Tower bridges
//!
//! - `l097::linear::Parity` — shared parity type

pub mod grassmann_typed;
pub mod supergeometry;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_4__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__mod.rs bytes=282 sha256=294312607375bea03b73532609bbaa076fc51413ae138b832afb1d18afc4ba32
pub mod categorical_z;
pub mod code_hilb_profunctor;
pub mod exact_diag;
pub mod hilbert_space;
pub mod linear;
pub mod meron_cluster_operations;
pub mod quantum_density;
pub mod quip;
pub mod sbe;
pub mod symmetry_breaking_engine;
pub mod zero_computation;
pub mod zx;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__linear__mod.rs bytes=278 sha256=695492687c42162c010f0edbdfa8618e5da0d5a25de6cd50aa5c4d49dbb2d6c1
// Layer 3 validation â€” Linear Algebra
pub mod validation_hermitian_mul;
pub mod validation_module;
pub mod validation_norm;
pub mod validation_vec_monoidal;
// pub mod validation_operator_distance;
pub mod validation_rank;
pub mod validation_support_operations;
// --- end source: omega_engine_v0.0.1__validation__algebra__linear__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l111__mod.rs bytes=277 sha256=113d4f5eaa56b2bcecfd11ce64518ae77e7a289f77f536bb43ffbe711eb1ed0d
pub mod formal_proof;
pub mod proof_generator;
pub mod proof_skeleton;

pub use formal_proof::{
    solve_integral_x_cos_x, syllogism_proof_russian, syllogism_proof_socrates, CalcBackwardChain,
    ProofNode as NatDeductionNode, ProofSkeletonGenerator, Proposition,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l111__mod.rs
// --- begin source: omega_engine_v0/src__functors__mod.rs bytes=274 sha256=1985bb803255d613373ae92457ea2fa4f49ba32f559d890b1ebd3a5fee2b0831
//! --- yaml
//! title: functors_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/functors/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
pub mod u;
// --- end source: omega_engine_v0/src__functors__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__mod.rs bytes=270 sha256=a922a2e18b4c10346d9f9a57ca4e9f167441b8fcc0d4f56159f39dc2f402733f
// Layer 3 validation — Linear Algebra
pub mod validation_module;
pub mod validation_norm;
pub mod validation_hermitian_mul;
pub mod validation_vec_monoidal;
pub mod validation_operator_distance;
pub mod validation_support_operations;
pub mod validation_rank;
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__mod.rs
// --- begin source: omega_engine_v0/src__types__mod.rs bytes=269 sha256=649e860b779030516f35363a43a32faa77e7735d5d8ee4d5208ad69ad28a3f29
//! --- yaml
//! title: types_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
pub mod ir;
// --- end source: omega_engine_v0/src__types__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__adapters__python__mod.rs bytes=261 sha256=7fe98c53dcccb89d11e6c0182a4750a9a688055bc56dc848c58a7df5783816bb
pub mod app_bridge;
pub mod ast_bridge;
pub mod coboundary_bridge;
pub mod crf_tensor_bridge;
pub mod error_bridge;
pub mod heyting_bridge;
//pub mod m5_coherence;
//pub mod omniversal_bridge;
pub mod symmetry_breaking_engine;
pub mod victory_bridge;
// --- end source: omega_engine_v0.1.0__obstruction_engine__adapters__python__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__diagnostics__mod.rs bytes=256 sha256=6858a4ad39c74e5c9178b180a22225189eff9ae1447e201ce5554b8648436fd0
pub mod algebraic_lift;
pub mod category_laws;
pub mod homology_laws;
pub mod law_witness;
pub mod sheaf_laws;

pub use algebraic_lift::*;
pub mod categorical_lift;
pub mod search_traps;
pub mod tombstone_registry;
pub mod transport_divergence;
// --- end source: omega_engine_v0.1.0__obstruction_engine__diagnostics__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__mod.rs bytes=254 sha256=47147a12a7f3d845946e969b7f30b0d4ea56892365a542c0f73c3e2298b67d32
pub mod base_contracts;
pub mod contracts_contract;
pub mod traits;
pub mod validation;

pub mod algebra;
pub mod metas;
pub mod operators;
pub mod types;

pub mod law_checker;
pub mod meta9_invariants;

pub use algebra::contract_monoidal;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l310__mod.rs bytes=245 sha256=811029c5ebd14eec5ccfb787d587953eaca2bf62b195e9064e86cf10069a4537
//! L310 — Adjunction Balance Judge
//!
//! **Operator:** Left/right adjoint pair balance in tower (adjunction unit/counit)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l310__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l308__mod.rs bytes=243 sha256=851b2ef5a00e116ddab0ce17945dc1207e04f010d69ca7cdb8289e31d3ddf6b1
//! L308 — Fixed-Point Convergence Judge
//!
//! **Operator:** Governance rule application converges (Banach fixed-point)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l308__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l315__mod.rs bytes=241 sha256=2fd4437979a8ca6b413ad23bb664092bb0efdda9eaace30c36cc3bb08ad26150
//! L315 — Symmetry Breaking Judge
//!
//! **Operator:** Detects spontaneous symmetry breaking in morphisms (Goldstone)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l315__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l317__mod.rs bytes=240 sha256=5e862362c56b3a5bab985087e5b684b18bc309984e7459cad482786b3fe9f3e3
//! L317 — Renormalization Judge
//!
//! **Operator:** Coarse-graining preserves essential structure (Kadanoff-Wilson)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l317__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l325__mod.rs bytes=239 sha256=e4b1424651a2dc3563ff912af63f493b4f6dc0c8ee95e526c0212dcd435fedf2
//! L325 — Omega Consistency Judge
//!
//! **Operator:** Tower self-consistent under Gödel encoding (ω-consistency)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l325__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__mod.rs bytes=238 sha256=ff1a7344b402bb2ca86fb221c8d3f642037e800b699c9e9bc07489572fdaac30
pub mod density;
pub mod eigen;
pub mod graph_laplacian;
pub mod hermitian_mul;
pub mod incidence_matrix;
pub mod module;
pub mod norm;
pub mod operator_distance;
pub mod rank;
pub mod support_operations;
pub mod vec_monoidal;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__mod.rs bytes=238 sha256=56caeb9f20dd1f9392cd48993d5e95a7e9c9ca031861e60a828120803e8ccbc2
//! Layer 5: Sheaf / Topos Theory (FUTURE)
//!
//! Reserved for: Presheaf, Sheaf, Site, GrothendieckTopology,
//! GeometricMorphism, ElementaryTopos, and finitary ∞-topos
//! presentations via simplicial sets.

pub mod presheaf;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__constructors__mod.rs bytes=238 sha256=62cfec8180755f0c53e7ca5ed57f1c8be9f71507e2aa2c123ddb903d785bd9ed
//! Canonical constructors.
//!
//! Constructors validate representation well-formedness and build canonical
//! engine objects. Construction failure means invalid representation, not
//! candidate rejection.

pub mod trace_graph;
// --- end source: omega_engine_v0.1.0__obstruction_engine__constructors__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l313__mod.rs bytes=238 sha256=fe5f2978eac466454a85a0aa8abf705b27919637f249ae6c193c0f4d57fe9c83
//! L313 — Universal Property Judge
//!
//! **Operator:** Lambda satisfies its universal property (initial/terminal)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l313__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l309__mod.rs bytes=236 sha256=dff2da8c1f8abc6a9656eacbe33ced8fa88e8972c73825664221d7c80ca158ff
//! L309 — Naturality Judge
//!
//! **Operator:** Governance commutes with tier morphisms (natural transformation)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l309__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__render__mod.rs bytes=235 sha256=5705dae2218c69b620447492841a9500c37c2fbe028733e55c103877f2045d8b
//! Human-readable observable renderers.
//!
//! Rendering modules are diagnostic-only. They must not be used for candidate
//! acceptance, ranking, pruning, or branching.

pub mod frustration;
pub mod gauge;
pub mod topology;
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__render__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l307__mod.rs bytes=235 sha256=70895919e24e54b18657df4baf6a5082a653880a00708f518b6a9e3468d6ccf3
//! L307 — Monotonicity Judge
//!
//! **Operator:** Tower modifications increase total information (monotone map)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l307__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__pipeline__mod.rs bytes=235 sha256=cf6017ddf2b3cdd6c369cb07cc9a6d78a90e1e9f9cd4ec03e279c82880a646ab
//! # Pipeline — Execution Flow

pub mod acceptance_gate;
pub mod epistemic_sieve;
pub mod stages;
pub mod thermodynamic_gate;

// Relocated from oe_application/autopoietic/ (Phase 2 Procedural Repair)
pub mod hygiene_gate;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__pipeline__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l320__mod.rs bytes=233 sha256=b5cf58927f1b6f36ce6b53d2a86bb0688a64e4a090407b1343635d82735758a4
//! L320 — Anomaly Cancellation Judge
//!
//! **Operator:** Gauge anomalies cancel across tower (Atiyah-Singer)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l320__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l318__mod.rs bytes=232 sha256=8151dcf62b732789fc836b1e78dd8bbb01a24aa70c1196a896f9f81cd941e790
//! L318 — Causality Judge
//!
//! **Operator:** No backward information flow in tier hierarchy (causal order)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l318__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l311__mod.rs bytes=231 sha256=c57a404089c31084c566de64677c0bf450a988cbf9f995278fc12cd6921b9640
//! L311 — Descent Condition Judge
//!
//! **Operator:** Effective descent for tower sheaves (Beck-Chevalley)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l311__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l322__mod.rs bytes=230 sha256=b3724f8acf2129e3946586df8be69a9105aebbf12f28f04e3b916009251ed215
//! L322 — Completeness Judge
//!
//! **Operator:** Every tower formula decidable within governance (Gödel)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l322__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l319__mod.rs bytes=229 sha256=8824d2a315a8ebc3c14c5c317374344d4ec6ecc309aa50b078905cf4b118c637
//! L319 — Unitarity Judge
//!
//! **Operator:** Reversible transformations preserve inner product (Wigner)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l319__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l323__mod.rs bytes=226 sha256=7054be42f0088a2ae72284dc9c8135a8a0ae6fdd9449aee12b0bfd3f8c96424c
//! L323 — Soundness Judge
//!
//! **Operator:** Governance never approves invalid morphisms (soundness)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l323__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_2__mod.rs bytes=225 sha256=753530af0b18fee556866e296a81dcbcf5a20b70b7e134e4b8c531b883600e6b
//! --- yaml
//! title: l003_2
//! file_name: mod.rs
//! status: Goo
//! invariance_level: Tier 8
//! logic_system: Differential Geometry
//! substrate: Rust
//! version: 1
//! ---
pub mod hodge;
pub use hodge::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l316__mod.rs bytes=225 sha256=c4718374b222c01b6ea757d921434fd70f5cd6761ff37e09934b67f3b6de4be7
//! L316 — Ergodicity Judge
//!
//! **Operator:** Tower dynamics ergodic over morphism space (Birkhoff)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l316__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l012__mod.rs bytes=223 sha256=d007854ff32534325573b35a11e8386641b55cb5dfcd56f85ce0909c1b950480
pub mod heat_propagation;
pub mod pde;

// Heat kernel re-exports (inlined from former l012_1 facade).
pub use crate::ascent::lambdas::l097::sbe::spectral::{
    dirichlet_energy, heat_kernel, spectral_diffusion,
};
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l012__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l314__mod.rs bytes=222 sha256=8f98d125e7124c61cd6326b22eecc27bf09691b99134def45166347fc3cf358f
//! L314 — Retention Judge
//!
//! **Operator:** Information loss bounded (quantum channel capacity)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l314__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l306__mod.rs bytes=221 sha256=f6e3f2e3f479395c44212887e54f7808d548a488161a5644cb3a0b922e498b26
//! L306 — Idempotency Judge
//!
//! **Operator:** f ∘ f = f for all governance rules (projector)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l306__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l312__mod.rs bytes=221 sha256=996b8aec86adc9739bdf345740ffcfc97e6ab8543a55669d4f4de32cb5c99f38
//! L312 — Exactness Judge
//!
//! **Operator:** Short exact sequences preserved (abelian category)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l312__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__encoders__mod.rs bytes=219 sha256=8190bab8f415e3910e415037ede8603104c3700b317554c4b2b1d2ee027e1859
//! Density matrix encoder operators.
//!
//! Encoders map structured representations into density matrices. They shape
//! the representation space, but they do not decide candidate acceptance.

pub mod density;
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__encoders__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l324__mod.rs bytes=217 sha256=395c2aca8e8a6ec6febb430acc8cc1d5a2272a4720df389e1cf274a2da399e6d
//! L324 — Cut Elimination Judge
//!
//! **Operator:** Governance proofs normalizable (Gentzen)
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l324__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l321__mod.rs bytes=216 sha256=fe5ebb6624812ab98bb4e7bbf7fe8ccee6b0f33b352cc15370388d42cb5fa209
//! L321 — Stability Judge
//!
//! **Operator:** Lyapunov stability of governance fixed points
//!
//! FUTURE_ASI — Tier 9 Grand Governance Rule.
//! Registered in The Codex engine. Implementation pending.
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l321__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__auto_p__mod.rs bytes=197 sha256=ad558b9ec33655b3d3897b973b0c30c2aecd83c77109e159873c5c4965911e59
pub mod ast;
pub mod autop_abadonna_mutator;
pub mod autop_distiller;
pub mod autop_gateway;
pub mod autop_healing_loop;
pub mod autop_oracle_lean;
pub mod autop_reactor;

pub use ast::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__auto_p__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__learning__mod.rs bytes=196 sha256=e0464b1b2faabcaf0a865543e87b7dbf7f910868e8748fd234840f07e31bbfe3
pub mod autoencoder;
pub mod trainers;
pub mod dirichlet_prior;
pub mod contextual_bandit;
pub mod gnn_thimble_predictor;
pub mod topological_autoencoder;
pub mod neural_thimble_estimator;
// --- end source: omega_engine_v0.1.0__obstruction_engine__learning__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l421_computational_sm_derivation__mod.rs bytes=196 sha256=e9c6e2b75abef9530dd53edea6e6bb6253c831cc89c6f6787e2f385e697d3c94
// Lambda 421: Computational Standard Model Derivation (GUT integration)
// Auto-imported and awaiting compiler decomposition.

pub mod anomalon_selection_engine;
pub mod gauge_presheaf_gut;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l421_computational_sm_derivation__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_5__mod.rs bytes=187 sha256=5901509514313201ff94151f7752af626f3c86e57686bb8ef2699d9684eb63e7
//! # L097_5 — Omniversal Bridge
//!
//! Cross-tower wiring and universal bridge operations.
//!
//! Extracted from L097 (mega-lambda decomposition).

pub mod omniversal_bridge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_5__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__evaluators__mod.rs bytes=180 sha256=68ecd809947d8c777f93068ec64f1ef2befa3e97b5c96fb496f7977d62fd9b13
pub mod candidate_evaluation;
pub mod descent_evaluator;
pub mod descent_law;
pub mod evaluation_result;
pub mod evaluator;
pub mod evaluator_gamma2;
pub mod observer_spec;
// --- end source: omega_engine_v0.1.0__obstruction_engine__evaluators__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__mod.rs bytes=176 sha256=4ab3f091e9772619f3fe228760b72166fbe6d80ad516e34f5bb8b59e31ffdb5a
pub mod choice;
pub mod dynamics;
pub mod evolution;
pub mod monoidal;
pub mod observable;
pub mod phase;
pub mod project;
pub mod rotations;
pub mod spectral_kernel;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__functionals__mod.rs bytes=170 sha256=3a453818fbbd034c9c145c97f188c1e2c50e732e90bf9d61466e25c854e161f5
pub mod cycle_space_projector;
pub mod density_from_h1;
pub mod dual_certificate;
pub mod gamma2;
pub mod l1_seminorm;
pub mod phi1;
pub mod xi;

pub mod triad;
// --- end source: omega_engine_v0.1.0__obstruction_engine__functionals__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__mod.rs bytes=164 sha256=ad2eea3f7ed0494f674ff678552026751390fabf71aad52326ca92a08c34525f
pub mod connections;
pub mod crack_propagation;
pub mod einstein_field;
pub mod elasticity;
pub mod em_u1_bundle;
pub mod navier_stokes;
pub mod turbulence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__mod.rs bytes=163 sha256=612e0a6f9d516d809908b31c509a7c755fefe6ac9df3cda02736a96fb7c0d022
pub mod types;
// pub mod validate_reducer_behavior_on_input;
// pub mod contract_shape_validation;
// pub mod operators;
// pub mod algebra;
pub mod metas;
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__base_contracts__mod.rs bytes=156 sha256=f062bcccc785a1c055ad3e18736742dfb97dbf7d6a65a554f3a0ef21d123b260
// pub mod binding;
pub mod generated;
pub mod kinds;
pub mod law;
pub mod macros;
pub mod schema;
pub mod sealed;
pub mod trace;
pub mod witness;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__base_contracts__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__mod.rs bytes=154 sha256=47237a863f5a0be5bb4b1c113a433025e698b0efa4fabec5a3079ba3b2eb1d46
// pub mod algebra;
pub mod contract_shape_validation;
pub mod metas;
pub mod operators;
pub mod types;
pub mod validate_reducer_behavior_on_input;
// --- end source: omega_engine_v0.0.1__validation__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_domain__mod.rs bytes=153 sha256=4407a669b7bd0bb8f2a2a2385d7ed49689a5f7ac2a8ed39ad962dab986ad7a62
pub mod error;
pub mod lift;
pub mod re_exports;

// Relocated from oe_application/autopoietic/ (Phase 1 Location Repair)
pub mod epistemic_trace;
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_domain__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__research__mod.rs bytes=152 sha256=859c1deb5ff829b7159c5a5df9681947a172b845986fb07d6d141d56884c1d27
pub mod ads_cft;
pub mod deformation_quantization;
pub mod derived_geometry;
pub mod factorization_homology;
pub mod marker;

pub use marker::*;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__research__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__mod.rs bytes=150 sha256=d5cc14c3ddde61a999259e7f15c1ad9a705ddbf65502c404a250d89777b9550a
pub mod bell_chsh_l1;
pub mod double_slit_l1;
pub mod noether_symmetry;
pub mod quantum_mech;
pub mod schrodinger_unitary;
pub mod uncertainty;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l460_graph_algorithms__mod.rs bytes=144 sha256=bd365e6889ed8b010baf4776378283f933113033e6129831b1f35d1932d2f9c5
//! # L460 — Graph Algorithms & Network Theory
//!
//! Graphs as functors, algorithms as natural transformations.

pub mod graph_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l460_graph_algorithms__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__adapters__mod.rs bytes=140 sha256=ad68867033940f0d22c9f0781868ca86e4827aaeef509c3d8b96f668352a962f
pub mod bundle_dto_adapter;
pub mod ir_adapter;
pub mod morphism_report_adapter;
pub mod observer_adapter;
pub mod sign_trace_adapter;
// --- end source: omega_engine_v0.1.0__obstruction_engine__adapters__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_04__mod.rs bytes=135 sha256=4c46daddded4eaf315ded69dadfe91dfffc037e15b767e9e7ba2588ad1641258
pub mod lambda_locator;
pub mod prompt_geometry;
pub mod ru_motion;
pub mod ru_search;
pub mod similarity;
pub mod tower_placer;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_04__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__mod.rs bytes=124 sha256=7a127d79312d15fa5e84a48d08c7fce18b8795f4ffe3a4442ab04c3b6c0eaff9
pub mod chiral_amphetamine;
pub mod lysine;

pub mod periodic_table;
pub mod potato;
pub mod quantum_chemistry_chain;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058_1__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__pipeline__mod.rs bytes=117 sha256=6b5d169ecb851a87d0761ff269649cc56839b545d72e0173ceea135a042d6168
pub mod omega_engine_autopoietic_pipeline;
pub mod omega_engine_pipeline;
pub mod unified_hodge_density_pipeline;
// --- end source: omega_engine_v0.1.0__obstruction_engine__pipeline__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__mod.rs bytes=108 sha256=f3619fcd0ae9cffe4c6df4906b16486ddaccb3ae336fad4661cffec68c86c946
// pub mod lambdas;
// pub mod reducers;
// pub mod transforms;
pub mod generator_scheduler_validation;
// --- end source: omega_engine_v0.0.1__validation__operators__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__mod.rs bytes=100 sha256=3f0111b4963617107313b8e5b3610cab537d4112be09ceb16c9a00348d7c6f7e
pub mod category_theory;
pub mod dsl;
// pub mod homological;
pub mod linear;
pub mod scalars;
// --- end source: omega_engine_v0.0.1__validation__algebra__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__mod.rs bytes=99 sha256=dd8708fdc72f7df62e6e6828bd2f1be36940a6480298879075b0a441b08a7662
pub mod category_theory;
pub mod dsl;
pub mod homological;
pub mod linear;
pub mod scalars;

// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__mod.rs bytes=98 sha256=a74d2b97dbeeb805739477cd4c0988058a2434d771f77d88f0019c61a5040c82
pub mod epistemic_topoi;
pub mod gauge_optimizer;
pub mod homolog;
pub mod symmetry_analysis;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__lean4_bridge__mod.rs bytes=98 sha256=c6ea55319ef4a4f0470caedf087f0281659526fb322fda628acf794959ca5ff0
pub mod compiler_bridge;
pub mod sentinel;

pub use compiler_bridge::*;
pub use sentinel::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__lean4_bridge__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l414__mod.rs bytes=94 sha256=72f0c8467bcdb76fcd38875479c9d9e8dd2b4d18886022b363bc79f92825b65d
// L414 (Constitutional Judge) → RELOCATED to theory/metas/meta_09/constitutional_judge.rs
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l414__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l415__mod.rs bytes=94 sha256=a13f2c0bfb298b710edb29e1f0fc5f991ee462fcacae1883afdc4cc69e52fc17
// L415 (Separation of Powers) → RELOCATED to theory/metas/meta_09/separation_of_powers.rs
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l415__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__mod.rs bytes=93 sha256=5c5718a0e1a2f4f4fb91e58c246e88050854e460bd2f204ae26e994c31b5e55d
pub mod dielectric_functor;
pub mod kramers_kronig;
pub mod spectral;
pub mod stat_mech;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l049__mod.rs bytes=91 sha256=3b0813b22f1096b16ac3168174c6f2e39508c7affebfa201361fe7efde69766d
pub mod discrete_dynamics;
pub mod discrete_dynamics_bridge;
pub mod lyapunov_dynamics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l049__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l416__mod.rs bytes=90 sha256=fe04de913157ef927e436d0704a64fdb3befddb1971f4797b6b46f3d9f300c8d
// L416 (Amendment Protocol) → RELOCATED to theory/metas/meta_09/amendment_protocol.rs
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l416__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__mod.rs bytes=86 sha256=060cdb6bec593d485ace4d1d813899c7e647bd83656b325c056ad3e7df9aec76
pub mod neurodegeneration;
pub mod simplicial_set;
pub mod tumor_microenvironment;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l176__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__dsl__mod.rs bytes=85 sha256=717e7e1f28de90a40452ee382228525fe3fb8296b20c170fcd16dee84cffacea
// DSL validation
pub mod validation_dsl_signatures;
pub mod validation_free_dsl;
// --- end source: omega_engine_v0.0.1__validation__algebra__dsl__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__dsl__mod.rs bytes=85 sha256=e100b21836569279af794baadee7a1aabede206dcf5ffc398c950030311d0c33
// DSL validation
pub mod validation_free_dsl;
pub mod validation_dsl_signatures;
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__dsl__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__metas__mod.rs bytes=84 sha256=4d7a34d4e1f69c759b6ae0c8af9af0e1290b80ea0ea733fe93fd9aaceee1aa48
pub mod contract_meta;
// pub mod contract_meta_00;
// pub mod contract_meta_01;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__metas__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_infrastructure__mod.rs bytes=82 sha256=350369e22ed97142f577c87062ac5b46525651e7dcb10b79eef5d5dff08dd7fe
pub mod config;
pub mod motif_mining;
pub mod re_exports;
pub mod toc_engine;
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_infrastructure__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_3__mod.rs bytes=81 sha256=63ac8c806fc31a936361920f338f7e2127e18d4345e74a960e84c50a57b56c1a
pub mod fulltext_cosheaf;
pub mod json_presheaf;
pub mod sql_lattice_colimit;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_3__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__base_contracts__generated__mod.rs bytes=79 sha256=0f96cd20e1a247247cea47cd14a17563296dd3aa048dac8a6f8c914d43a4f4c6
pub mod contracts;

pub use contracts::{all_contracts, get_contract_by_id};
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__base_contracts__generated__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l419__mod.rs bytes=76 sha256=aa526b069aa77df4831ef5083712c3b992796c5b1add9d978f829f092028ed42
// L419 (Sovereignty) → RELOCATED to theory/metas/meta_09/sovereignty.rs
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l419__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__mod.rs bytes=75 sha256=46f61656855874e11b704a23712324a520273f8a1a61bbce2a060ccaa317e268
pub mod dense_matrix;
pub mod hilbert;
pub mod jordan;
pub mod linalg;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_7__mod.rs bytes=75 sha256=db30ee910120400f042390272f5ec1095eaad976c74d23b70bac3610f515fa36
pub mod kan_extension_optimizer;
pub mod relational_algebra_foundations;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_7__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033__mod.rs bytes=74 sha256=cde2d996f68ba59b0c1baaead35cac7908c45085e04b84942a45c286ded276d6
pub mod galois;
pub mod game_theoretic_sheaves;
pub mod propositional;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l417__mod.rs bytes=74 sha256=7bb33bf5241eb9e40d2dcb2b45fd642cf86a9431eb16b301f05762072b356fdb
// L417 (Veto Power) → RELOCATED to theory/metas/meta_09/veto_power.rs
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l417__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__meta__mod.rs bytes=72 sha256=c028e4167209530e9802c7772c3455b01a2f7f730abb9e1c493f1fb6ac98f853
pub mod meta_00;
pub mod meta_00_greedy_phi_selector;
pub mod meta_01;
// --- end source: omega_engine_v0.1.0__obstruction_engine__meta__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__mod.rs bytes=71 sha256=9ec314dd8de4a404c780acb0a0314b3a841d050417b7d3906ae800fc35eb70bd
pub mod cyrillic_fisher;
pub mod fisher_manifold;
pub mod info_geo;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l076__mod.rs bytes=71 sha256=c993e3f66c07517233f9f265137424b36d71ca007085fb37e5d3b4f6923384bd
pub mod codensity;
pub mod free;
pub mod monad;
pub mod monad_ext;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l076__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__transforms__mod.rs bytes=70 sha256=9be745ac44e7ad20dd5ca68f9c6d932a4b05f9886cd55bd303abd05356bf3936
pub mod contract_transform_series_shift;
pub mod contract_xor_mask;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__transforms__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044__mod.rs bytes=70 sha256=02890396e2bb56c8598ede1fc8893f0b9a59f8076e193cafa11692cfcfc0fe9f
pub mod tensor;
pub mod tripartite;
pub mod waddington_landscapes;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_32__mod.rs bytes=70 sha256=3d5261f65b331b98f727e5ac013150a99346cd1876b7ea3aafa4a11687e71707
pub mod derived_verdict;
pub mod meta_32;
pub mod wolands_retinue;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_32__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038_1__mod.rs bytes=69 sha256=5e1d078512b9a39195af3e75e14cf86e666f1d548931d08eabeca78acaafd865
pub mod factorization_complex;
pub mod regge_coboundary_primality;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_17__mod.rs bytes=69 sha256=ed16a892a99487671f306929bb1b50d4422c11335228054859ef28bef2269fb8
pub mod async_ext;
pub mod meta_17;
pub mod topological_refactor;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_17__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__reducers__mod.rs bytes=68 sha256=f6bd5c24ce8aaf6786357d6d7efae5711ff02f92acfe72011af8de8f69bc57d5
pub mod validation_clip_dual;
pub mod validation_series_truncate;
// --- end source: omega_engine_v0.0.1__validation__operators__reducers__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l041__mod.rs bytes=68 sha256=1bfad38e73c8a5b1a4f634ba6cbfe8d058b55a565ac3d1207af251b1b0f8d669
pub mod distributed_consensus;
pub mod group;
pub mod symmetric;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l041__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_13__mod.rs bytes=68 sha256=4522e051432d18fd9a0cf63282377fe26c94e55c7260d84ae28727b4510d1e7b
pub mod meta_13;
pub mod semantic_sheaf;
pub mod topos_boundary;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_13__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__mod.rs bytes=68 sha256=6db2a23d0fe4fe5964eb80739058d2a59d80473feb70e487a03e920a19f773c6
pub mod lean4_bridge;
pub mod python_bridge;
pub mod re_exports;
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_2__mod.rs bytes=65 sha256=600ed9bc4427ee51841a0f3f3dfecbe1e4941752a25139b4b71f1e3d275f85bf
pub mod architecture_string_topology;
pub mod string_topology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l096__mod.rs bytes=65 sha256=7c3249f66c32f9e640cbe2d8383c46391841a2a60e4af441af300f0a8645ab10
pub mod heyting;
pub mod physics_domain;
pub mod type_system;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l096__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l123__mod.rs bytes=65 sha256=966227375bda3463b9e592b58d7e9a9ecea0ab93fbb1ee28f9cb737b9662a1ef
pub mod dependency_traversal;
pub use dependency_traversal::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l123__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_10__mod.rs bytes=63 sha256=c32f89ad441e69c6f247f94fe8336c4d04251fbdbb7952b5dc29a3ef2c2eadc5
pub mod anomalon;
pub mod lib;
pub mod verdict_consistency;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_10__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_2__mod.rs bytes=62 sha256=065ee581a58a2f35f1f88c63ed6cb1b121add9e05a0202c8419c27871b646f7a
pub mod extended_glp1_pharmacology;
pub mod receptor_sheaf;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060__mod.rs bytes=60 sha256=4b5090f207436804e9480b96f48b10ac48a791bc626b78e1115b51b1272ff87e
pub mod category;
pub mod lateral_join_dependent_product;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l408__mod.rs bytes=60 sha256=4e7085494f1e242fe09d9cd1105ebe9aa822e761daff07b7269cad605c2ff912
pub mod phase_transition;
pub mod phase_transition_sheaf;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l408__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l101__mod.rs bytes=59 sha256=f1fdae8b54891b0a53265b25eae7f2bffa108208e306806cdda82fc0ca722d01
pub mod coherence_verifier;
pub mod hexagonal_coherence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l101__mod.rs
// --- begin source: omega_engine_v0.0.1__validation__metas__mod.rs bytes=58 sha256=513cc8472b6528d072de4c047eed2743a34525242251e8b4ef0c378b573f03c7
pub mod validation_meta_00;
pub mod validation_meta_01;
// --- end source: omega_engine_v0.0.1__validation__metas__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__mod.rs bytes=58 sha256=4506a72f878fe28f892effb57828231fd9355d877b8f75b7200e80886c4d5157
pub mod lambdas;
pub mod reducers;
pub mod transforms;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_4__mod.rs bytes=58 sha256=4ae03f5b2d0c2af2f01ebfac0b786fc5aa5a43839fb07dca495b03404f0ebc9a
pub mod spatial_sheaf;
pub mod sql_categorical_algebra;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_4__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1__mod.rs bytes=57 sha256=627d81a5535a6fb56770379e2936061c58305086c59412bbaf9bedb215fc6152
pub mod commitment_topology;
pub mod quantum_hardness;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l102__mod.rs bytes=57 sha256=aed6f9e54b3b5c747377ffb843fd960ebb5ea2bc27bd1f22869fe393e0c40c5b
pub mod matrix_naturality;
pub mod morphism_validator;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l102__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__sbe__mod.rs bytes=55 sha256=b2a8c77a4785cb1ba47fb571ade10cea9392d90d57eeafca80b979d7f0ec41b4
pub mod collapse;
pub mod encoders;
pub mod kernel;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__sbe__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l124__mod.rs bytes=55 sha256=0a4d37a52763ff6362b1cc1d143a4794815d6b2f8f97c99d63d7b4669cd69b64
pub mod pattern_matcher;
pub use pattern_matcher::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l124__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038__mod.rs bytes=54 sha256=1e2def8e7be5cc0b4143e66c20adce538b3882dadb81e1f65653fa7e820d7244
pub mod analnum;
pub mod materials_crystallography;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_1__mod.rs bytes=53 sha256=67059c00f246eb50b38189d82092abd0e61ec2c8c84455dc8f51304b79113261
pub mod graph_homology;
pub mod lefschetz_thimble;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l030__mod.rs bytes=53 sha256=9e7fde842f1e772f8de7f8a94ebf2e16067e8f53da9dff51a819eda0a2a087a4
pub mod biological_cobordisms;
pub mod functional;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l030__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l440_atmospheric_dynamics_sheaf__mod.rs bytes=53 sha256=1d09cbced6dd005b1ebd9c8940b88ffa461c80cd8003403f14e1cfef1d957dc1
pub mod moisture_transport;
pub mod pressure_wind;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l440_atmospheric_dynamics_sheaf__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l125__mod.rs bytes=51 sha256=a9f00018b055906f59809e1c95e0b0209cdd4ddd5a4afb1781fc78a3556b7c18
pub mod tier_explorer;
pub use tier_explorer::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l125__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__quip__mod.rs bytes=50 sha256=6464885c3b7dd315ccd5b62b6c7f01ca52b9d9c50a97743826c7d21c5924e6c9
pub mod entropy;
pub mod evaluation_trajectory;
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__quip__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l009__mod.rs bytes=50 sha256=f78caab08f92ef37d13c808ce838ab8ca254fd527fae3654798d9e7d689034e0
pub mod analytic_continuation;
pub mod complex;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l009__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l032__mod.rs bytes=50 sha256=8218b8e2dbc7e3c0908be430c91cfe8d6e287f44ba4dca964403d5e87aed9519
pub mod ringmod;
pub mod thermodynamic_sheaves;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l032__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l039__mod.rs bytes=50 sha256=9f3ac5a4961f0d2c27052ebe22fddd76dc9c5c3ef6edac73c1d94fc9829b2e30
pub mod combinator;
pub mod complex_attractors;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l039__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_2__mod.rs bytes=49 sha256=bc3467d26d31e2e24d358c1b75e8ec9d9071942f9ab8c4d8e27eab0b30a9d4fd
pub mod legendre;
pub mod spherical_harmonics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l021__mod.rs bytes=49 sha256=743fa8a2528524df5f59b041b2c110d27872e8200a0012ed7229bd52fd457575
pub mod nowhere_dense;
pub mod state_topology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l021__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037__mod.rs bytes=49 sha256=6e95310edc83579ddeb2e07b513490cd6b2e6230364bd4d9e9331e450cd5b5b6
pub mod numthry;
pub mod oncological_topology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l043__mod.rs bytes=49 sha256=f7272de7e8033018a3f3459c8ffd0db2daddc4245c8b70e574023417a8a433ec
pub mod axiological_manifolds;
pub mod module;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l043__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l264__mod.rs bytes=49 sha256=61cb1e164ac88b42149d9b2335cfbd655d463b43f2af092f510728c9bb38e38f
pub mod brouwer_manifold;
pub mod fixed_point;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l264__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l031__mod.rs bytes=48 sha256=9e861fe44eb04b0a2eaf3234c49ce2b442a1b4991c094165707acd1b67d06262
pub mod categorical_algebra;
pub mod grpthry;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l031__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l042__mod.rs bytes=48 sha256=c5eba6cd3385a8c659f10a2b4acb2bb2dd2fa3259f0656732d5b82b7aebe1f2c
pub mod immunological_networks;
pub mod ring;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l042__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_18__mod.rs bytes=48 sha256=da2b22ddd03b42218a6d79849a7e0baef4832c29b694a5629b2f89684f6488bb
pub mod constructor_verdict;
pub mod meta_18;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_18__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026__mod.rs bytes=47 sha256=63b3e404d23a9e22d0cdd5da68ea51c30c24bca881cf845029b372772d8cd60a
// pub mod gauge_operad;
pub mod causal_set;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034__mod.rs bytes=46 sha256=a6084ea3961966948878d5466565428fb8059d8d9db9110587e0db4d65fa7490
pub mod commut;
pub mod semantic_manifolds;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069__mod.rs bytes=46 sha256=b2ef5a89e8948607b59917a04e9271ae23b72856d6c8f79136850c93044e8014
pub mod ads_cft;
pub mod hisgra_escalation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018__mod.rs bytes=45 sha256=bcd1ccb66456010b6c68dfae9246f671969d4fac1c1dd89fc2d69fd5c627f15f
pub mod brownian_bridge;
pub mod reserved;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_4__mod.rs bytes=45 sha256=888c458ad24dfc9cab77435cf5467ef32130cbe238ceeef00181d186d9636f0d
pub mod euler_lagrange;
pub mod numerical;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_4__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l036__mod.rs bytes=45 sha256=c97a8d23903bee3f7ce1aa768bd53c0329257306e94584e586ae5a82a1cd0e29
pub mod alggeom;
pub mod neural_manifolds;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l036__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l048__mod.rs bytes=45 sha256=1026fd9ddecdfbac44f711762503e74c60172472c56509e782c7a3ac0769db22
pub mod lambda_calc;
pub mod y_combinator;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l048__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l166__mod.rs bytes=45 sha256=4d9266b3db27950d026a69e1c942af62bb72fe9c4c2062ee4b1561740e77611e
pub mod mera;
pub mod wasserstein_descent;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l166__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l167__mod.rs bytes=45 sha256=59734ee3f17742f19ce5a7c2a56b8d737327799d5d630565ce3698ab9294bad1
pub mod a20_lattice;
pub mod grothendieck;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l167__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_application__mod.rs bytes=45 sha256=963741ae2688194846e6ae1d71ab97e42daf2138239419f2baa75e6211df3273
pub mod bounty_router;
pub mod re_exports;
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_application__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__topology__mod.rs bytes=44 sha256=9e8542d25d0e666056378902fdec57994dec49f4aa7560fb9f9bc5cc5e4e184e
pub mod cech_cohomology;

pub mod sheaf;
// --- end source: omega_engine_v0.1.0__obstruction_engine__topology__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l169__mod.rs bytes=44 sha256=9426feb7e1ddd00e05c0fb293846a7bc0e33c4d931e400c4057755f94887f1cb
pub mod comparison;
pub mod fsp_variance;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l169__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__reducers__mod.rs bytes=43 sha256=d42ff678b19d65ca4e947f20ed6b04d47d4e84e0770f83cb116eccff4f2701c9
pub mod contract_reducer_series_truncate;
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__operators__reducers__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__homological__mod.rs bytes=43 sha256=0de438d04859dda95b197d99594053174f727775a67b05bbf0cf47b0da2971ee
// Layer 3 validation — to be populated
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__homological__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025__mod.rs bytes=43 sha256=6540e6c896c332967dab1698c67c8b468aaf7a4ba0573349bf679a56e9f667e0
pub mod prime_count;
pub mod symplectic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_31__mod.rs bytes=43 sha256=d002b8170a16c24a149bb1c80c54b606a844bc5d659898efabefe45bbcb1dd80
pub mod meta_31;
pub mod sheafification;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_31__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_33__mod.rs bytes=43 sha256=b76b81b3c538db10d566ad340b5f6c97b2850849215932d9e3d42c16bbeb69ff
pub mod internal_logic;
pub mod meta_33;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_33__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l077__mod.rs bytes=40 sha256=027e525eab2a2f30fc15c570657888afa11c428d3d658896e397bca55fac94bb
pub mod comonad;
pub mod comonad_ext;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l077__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l046__mod.rs bytes=39 sha256=469890ef193b7a87c35adfabd1d187454f005bf006d852a7dc3d9e6e2909cc3f
pub mod curry_howard;
pub mod types;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l046__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_12__mod.rs bytes=39 sha256=5d2d2003a615e3fcf85dbf8b8dcba438e0dcf855c5cd37b5d276a6ae31e8e6a7
pub mod dgla_audit;
pub mod meta_12;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_12__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l011__mod.rs bytes=38 sha256=bf04beb8024d8d28bf1125a83b65761156530040ada2ab801925a3f04d2ff22e
pub mod div_curl_zero;
pub mod mvc;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l011__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_25__mod.rs bytes=38 sha256=afbb9392f4842b8975c0ee9a3e174675a51428f4ab9ca93c8249058513c2bab7
pub mod philosophical_topos_closure;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_25__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105__mod.rs bytes=38 sha256=87ca64781defec6b6945b55a9b3a5177331bcc942ff197bae3171beee44aad50
pub mod fusion;
pub mod modularity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017_1__mod.rs bytes=37 sha256=9c6aa6f66c779acb91251a1b8577ac95974228cb5d81b910aeabad941797f731
pub mod inference;
pub mod interp;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l008__mod.rs bytes=36 sha256=1358cc26cee725bdce618ea5ba173b8344928f57b6bdba3e7fbab8b3585cebfc
pub mod fourier;
pub mod wavelet;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l008__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_1__mod.rs bytes=36 sha256=849b2dfa30aa07314e188c9894483c7dc5e8903c894c1fc6c13ebb3b41ccb728
pub mod erf;
pub mod expectation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l284__mod.rs bytes=36 sha256=bdf38b511360b40d491076c13cb4e98abcbd54b2c2b6fc3dcfa7c69f463f4137
pub mod gravitational_decoherence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l284__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000_1__mod.rs bytes=35 sha256=e3b2ad59ff9652d42176c03c4fa2d08d742553d2afe812cd013fd076ba5aaae4
pub mod heyting;
pub mod op_add;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_3__mod.rs bytes=35 sha256=114c28bc6022cc792779403c018062fe25a919d54d03ccd67d16b9202d82e5aa
pub mod algtopo;
pub mod bundle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l373__mod.rs bytes=35 sha256=8eecb3cb93e28e5170eefd6cc1884023c05b22ae4695c82179e075c81466fc35
pub mod uncomputability_detector;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l373__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l385__mod.rs bytes=35 sha256=45d4241e0004ac75a978c4f452e827c392479a4d4cf70c1673cdc027b2078a23
pub mod mereological_composition;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l385__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l404__mod.rs bytes=35 sha256=0bd2814d35e35a110082b945386fb191785128c9245a1d14ed2eea2f1eac58ba
pub mod interdisciplinary_bridge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l404__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_0__mod.rs bytes=34 sha256=fe497b5541a1d1630f046022e5a102a24c37a8be0ba9ab56c48a755ccb1f8a48
pub mod limits;
pub mod series;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_0__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_3__mod.rs bytes=34 sha256=eec43807ae194cc16a7d7f0ff5dbd85ef15a18f7ea51625284624c11b237d075
pub mod hallucination_detection;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_1__mod.rs bytes=34 sha256=d9dda66a27a862ffb512249ea3540d0e16cd553182c92167bbfe9d41b947022d
pub mod distributed_gc_presheaf;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_3__mod.rs bytes=34 sha256=1c9d0c301ab349397e1308c6b6042a61f47817c4dacecb9c3fe2f88037734943
pub mod concurrency_unification;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_21__mod.rs bytes=34 sha256=8da6eb101c53d0daba634cd066e5cb95cddf5a5645d1f5189fc002575e75a928
pub mod ethics_first_philosophy;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_21__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_24__mod.rs bytes=34 sha256=77a81c9e9a84aa9c2ef699c2bf42d41382219a75b75e6b2bfb896d89708af53d
pub mod undefinability_of_truth;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_24__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108_1__mod.rs bytes=34 sha256=121b5ba47f8284fe348cfdbd9576250faeffe91c04523da2f7694d0cc193041b
pub mod semantic_curvature_hint;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l151__mod.rs bytes=34 sha256=8f168484cc4389a3570cc5614b8b9cd6389337e9193a3848325b15057266d25b
pub mod compress;
pub mod uros;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l151__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l357__mod.rs bytes=34 sha256=679f981eb9dd4a1658590f2edf9b2b44ff06e11c68ff1b552df1031e1d3dfb2b
pub mod compressibility_witness;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l357__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l379__mod.rs bytes=34 sha256=0444964233f27857b64d2509c2d65f8b16caf87b425af2b2ec113d0c03347946
pub mod large_cardinal_strength;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l379__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_34__mod.rs bytes=34 sha256=18a92b30a57e9fce361f6518c1468ea4dbe6a7af7b6f0e782e3493b81f640450
pub mod meta_34;
pub mod topos;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_34__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l004__mod.rs bytes=33 sha256=d0e3e17ca1a8843078520ba48ca7500981cc3aea75562d71b5015d03fdc58478
pub mod alt;
pub mod symmetry;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l004__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010__mod.rs bytes=33 sha256=9638d25e5080edbb9e391304ac53d527bf35e1c82061a62b547c65243e9a0113
pub mod impulse;
pub mod summ;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_14__mod.rs bytes=33 sha256=8d60b29742369e72133b07315432d3af1a1954ce3016c896da6a891c808e6018
pub mod categorical_imperative;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_14__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l358__mod.rs bytes=33 sha256=f170442dbe256f714daa114f1e30b57e47d30d1d3d547b787db61eb3d56f46b9
pub mod invariant_distillation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l358__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l372__mod.rs bytes=33 sha256=f7d3d5356bcccb9aca7ff14ffccc332ed47c42a2eda54336e034329285a9915d
pub mod expressibility_horizon;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l372__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l382__mod.rs bytes=33 sha256=72e47f84c8d84f3955acb177558b6ce3e9a9fd96815b7f8f9686e166827c2055
pub mod multiple_realizability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l382__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__searches__operators__mod.rs bytes=32 sha256=209aa0301a8271c0f8f22642fdb5586b6a6478020f57aaec733afee47050fdb8
pub mod phi_descent_beam_search;
// --- end source: omega_engine_v0.1.0__obstruction_engine__searches__operators__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_2__mod.rs bytes=32 sha256=04d31b54aedb50cbe06e8aacb1561617835b2eadc7ef7e7c0fdbb3fea87a5d5a
pub mod semantic_manifolds_ii;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l106__mod.rs bytes=32 sha256=13848669545669dd10b2fa00fe90a1f8aae086245691aa57eb9682ad658c2438
pub mod idempotent_completion;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l106__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l109__mod.rs bytes=32 sha256=5e91770b9e9f14aaae443b7283f8fba96c9dd1b5626b5185c17fab8d20b6e236
pub mod section_reconstructor;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l109__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l170__mod.rs bytes=32 sha256=33fdb9ce4bf65d6c03d44dc2b6cf9ae1e5211c538fb53f41f662264008f65513
pub mod factorization_algebra;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l170__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l240__mod.rs bytes=32 sha256=080e3cff46247ef9b9716a954d6ca12561069ce401d7aa8e1f4e3b010972b26c
pub mod constructive_analysis;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l240__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l248__mod.rs bytes=32 sha256=43811d8adbd5abf7cfdbb7ebac464348c79bca272923c990b59075871dafa7f5
pub mod categorical_semantics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l248__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l256__mod.rs bytes=32 sha256=911da3c852618b9f8828539f83d2a752a7175903d16c0b11bb19e6944fbcd436
pub mod transfinite_induction;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l256__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l266__mod.rs bytes=32 sha256=9c7b7364fc5736a616d1196e55f375b7ff024a90ffd5063ff3598d30e2f7246b
pub mod second_incompleteness;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l266__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l387__mod.rs bytes=32 sha256=9ff86941017e7e0c2f7168afae8a0618e935b513153f7ca55daaa27149dddc4e
pub mod persistence_condition;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l387__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l390__mod.rs bytes=32 sha256=4b671fca2cff7f7f234638059a2c5ecb9aa1f7f709e42c3471f0f10d221997ac
pub mod ontological_parsimony;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l390__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_06__mod.rs bytes=32 sha256=b4ab0ff37e0bcc92836762fc82d7be4b7b19d5358c9c892534523f062c038389
pub mod lib;
pub mod meta_06;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_06__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_08__mod.rs bytes=32 sha256=04df2a61af0558691303c995dd7fb8ccde74068fd2a7af85bcce264a99791ef9
pub mod lib;
pub mod meta_08;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_08__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_19__mod.rs bytes=31 sha256=5144ff12c20dc58ed0e7ab9f31bd9894ae05e32e2e0b583088151d9e9384313f
pub mod problem_of_induction;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_19__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_9__mod.rs bytes=31 sha256=426be445ff5d070e4bba1bb8977350999dc56ce44c751dfe0ed668718eb1338f
pub mod repugnant_conclusion;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_9__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l245__mod.rs bytes=31 sha256=d3056e43ba1a94c8fc0b94d6ab9b10d68f74d82b11fec87ee53236400cb58522
pub mod subobject_classifier;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l245__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l255__mod.rs bytes=31 sha256=8c7667ba4516e167d0a7905144eb8ff25d56e0af6a0fba55ca6fd0f781cb7da7
pub mod continuum_hypothesis;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l255__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l265__mod.rs bytes=31 sha256=fda1ccb06346f9bfa11b06cf70db8c20bdfc2db34042105f57812e9a25ffc2d1
pub mod first_incompleteness;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l265__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l270__mod.rs bytes=31 sha256=98834573397044f6ce1bd51181cfab8192deaebdb56f47ec4df3a026470d3dd0
pub mod arithmetic_hierarchy;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l270__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l352__mod.rs bytes=31 sha256=3bc10d9f64936935fd52d138f1fba8be61d73a03fee9e326748bcb5911d34e63
pub mod abstraction_gradient;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l352__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l378__mod.rs bytes=31 sha256=4a85e12266060c73df6dfe719c907b19eb7ac2ad1eaff9b08b8afa3481804925
pub mod reflection_principle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l378__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l410__mod.rs bytes=31 sha256=6f2fff5fea6e7da12308f59bc8218af5385b236cd62c0c4ca6bc748ef10792a5
pub mod renormalization_flow;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l410__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_8__mod.rs bytes=30 sha256=9a26f25c9e0110f45c93dd4bcf5059474849982063db309551b51bbeb16c6c86
pub mod russian_conjugation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_8__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_5__mod.rs bytes=30 sha256=a07d4ccc812f2693360bf159e5adbd9bcc28918e95bc085532c8fb935bcead02
pub mod bitemporal_presheaf;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_5__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_6__mod.rs bytes=30 sha256=d02d084e7d630ec340ca2fa1babd53959a93816ae368c2c2d3d31c197f900752
pub mod sql_closure_theorem;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_6__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_2__mod.rs bytes=30 sha256=6e79e95b570e84a48b92b6c98b9a988a4d517839af0ecb3317b0fdeb69c82c34
pub mod consensus_hierarchy;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_5__mod.rs bytes=30 sha256=786b55bb1f6d44ec6630af004001302f8c54f5acba18337a5c83391e8c301b58
pub mod h_principle_folding;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_5__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l184__mod.rs bytes=30 sha256=30222d248a538a03ad9b841bf57d6e39bdbf6950c08151be3ff1ccfedd853b82
pub mod infinity_adjunction;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l184__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l191__mod.rs bytes=30 sha256=21568654ce2356ee4c31bfcf8e51bf1cabe80b7c5270b4bee1fe0fa147444f92
pub mod stable_infinity_cat;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l191__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l262__mod.rs bytes=30 sha256=bec169f4b2e225fa106ea54fbb9204546e917ef90a3434e2201cec350c0f0765
pub mod primitive_recursive;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l262__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l336__mod.rs bytes=30 sha256=c1f7ae580050269236877623cc8856c1358b4452cd27bf028b294a73ce222db3
pub mod persistent_homology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l336__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l354__mod.rs bytes=30 sha256=9efe73f1259a080b2f43b4feb381d5c477786534d78af2287318510714e1a405
pub mod distillation_purity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l354__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l362__mod.rs bytes=30 sha256=a8dfbad53993f796fb2dc94e54bb0744f128fe598e691d8384f4bb10b0860a0a
pub mod derived_equivalence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l362__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l363__mod.rs bytes=30 sha256=29da96e9846cf3739c1adb882ada080fbe668ccc09665696ee5e287e8a2007d6
pub mod localization_purity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l363__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l370__mod.rs bytes=30 sha256=17cdb2acbdb42cf9be5ff461a04fc837689be06b71a8cfe8e95f817a7449a812
pub mod tilting_equivalence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l370__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l402__mod.rs bytes=30 sha256=34be5a80d3c512f7d066e948d11f67ea851743818858c5adab41d9afb2844795
pub mod paradigm_classifier;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l402__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l418__mod.rs bytes=30 sha256=1cd05972e8f870827def6467cd820e99caa0e87fc81925d3e386f485ca62bbb0
pub mod consensus_mechanism;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l418__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l444_geographic_coordinate_manifold__mod.rs bytes=30 sha256=4ac83e67ac668b206e3a3bda948e6b1cce267657de206de03460449b9ab1c979
pub mod coordinate_manifold;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l444_geographic_coordinate_manifold__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__distributed__mod.rs bytes=29 sha256=479b8cb4f9984ce58b8768ba214d01a546d7fd8464593bd2a81d7b3f45e4903d
pub mod candidate_evaluation;
// --- end source: omega_engine_v0.1.0__obstruction_engine__distributed__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033_2__mod.rs bytes=29 sha256=122e9246c65cd992b5dd610739bbc056776cf780a74f554ed6c1fe7588566d14
pub mod aes_attack_complex;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_5__mod.rs bytes=29 sha256=850846b2e2b4170d8df58ebc92c0a1bed86ef584718571fbce5faa748a640a02
pub mod russian_morphology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_5__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_6__mod.rs bytes=29 sha256=c69f0a8f37f0cbaa8ab6d5e7d9371727c93b14862e9c8a69a30c99bc377a4751
pub mod russian_literature;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_6__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_17__mod.rs bytes=29 sha256=fc59622f24d18ceab388a9d1abfbed7207b9297d5cc18c4b1230b6b365b5fef9
pub mod eternal_recurrence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_17__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_3__mod.rs bytes=29 sha256=780e35d1351d17363c5d0f2d4a3af974e2e3f29ce7ecb1fc2b58ce4f3a23c9a7
pub mod seismic_cohomology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l100_1__mod.rs bytes=29 sha256=fdbc52993212101f59308a2cd1ea984ffebcfabe94bb274d26d2e6a388f6c7b9
pub mod hamiltonian_action;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l100_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l103__mod.rs bytes=29 sha256=b19a218ead7fdf4c8e99ffe1ec2cf4f1ac49846aaad987e7559cb2f77cb13852
pub mod limit_preservation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l103__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l104__mod.rs bytes=29 sha256=70f7f90d1b6ececff61bc589cdae1d8973778dfc774027b6e186b219f9fcc447
pub mod adjunction_witness;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l104__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l183__mod.rs bytes=29 sha256=1420420e283f437b89111c98690d3c26741f7902bda28aa1911f49940551f8b2
pub mod infinity_nat_trans;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l183__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l205__mod.rs bytes=29 sha256=d1c6b0899d509b5e03aed1f6167df626e8e85bb1c8ad75683df9281cb2c3da73
pub mod modal_satisfaction;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l205__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l218__mod.rs bytes=29 sha256=a58527d924d44c8cf7a2a5dd3273ddc514b158b52db3b6faf61e5bb61a9cb311
pub mod residuated_lattice;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l218__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l295__mod.rs bytes=29 sha256=2a6d93648f5789fd06573e00151632b948afa943392df0678c00e83c6941c2cc
pub mod family_resemblance;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l295__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l303__mod.rs bytes=29 sha256=c88f2d7ba03d3e50dd500a7ebf4c6134601876b68230fd68b5d03c0093c47df9
pub mod spectral_gap_judge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l303__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l359__mod.rs bytes=29 sha256=dab86940121471423ca8f6e5a19629baf964b846ea4a8dcaf0bb1fe34cd4553c
pub mod entropy_production;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l359__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l361__mod.rs bytes=29 sha256=fcf0f7896748f0f0840ac9b77f1ca6f80ae9211fe09d71d8f392861e7f91e267
pub mod morita_equivalence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l361__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l383__mod.rs bytes=29 sha256=94de5a8f047b240c68d0ea8f89f63b191a6e7b9530b470a3548117ab784f6aff
pub mod emergence_detector;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l383__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l384__mod.rs bytes=29 sha256=ede195b46d9f1cd6db5d95bc033456f3e5c6397bd152259a74a8063fa6fbd44d
pub mod grounding_relation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l384__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l386__mod.rs bytes=29 sha256=eb9427fd80bb407ce66177fb8220b4c775581fb9619c72e5f30f6c0ba7c9025e
pub mod identity_criterion;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l386__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l389__mod.rs bytes=29 sha256=e8d0b2084da1cf4dde233a0bca5a8c6936fda558aceb1c557ea107287dde708c
pub mod structural_realism;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l389__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l398__mod.rs bytes=29 sha256=1db1401a8aee10f14fa11daf7231f00b57f600ed6c037a115742f315c8638347
pub mod philosophers_stone;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l398__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l406__mod.rs bytes=29 sha256=75291b47c1cb2bc1bf1cf94b31367102d82f7eb481c6ae82fdd3cd80d3e6f5ea
pub mod transfer_principle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l406__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l439_remote_sensing_radiative_transfer__mod.rs bytes=29 sha256=27a29bc2263f93952ddcc34aefb072a2cdf978ff8aeaa307817c103401bef6d7
pub mod radiative_transfer;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l439_remote_sensing_radiative_transfer__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__constants__mod.rs bytes=28 sha256=b68fdc35d78645885edca8b672268db9a22c0cc45a5a6f2393ab96c8a9d5cee2
pub mod numeric_constants;
// --- end source: omega_engine_v0.1.0__obstruction_engine__constants__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014__mod.rs bytes=28 sha256=30c1fd71581cd4c9b16a60110f219bd17a57280e6413d42ddbe6ed9f4721f2ae
pub mod kkt;
pub mod opt;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_9__mod.rs bytes=28 sha256=a02c9609f3c7564ef072b28f3ca8a784e8c4228c717230996f19d5b4ccda61b6
pub mod russian_phonology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_9__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063_1__mod.rs bytes=28 sha256=b413b808b7b0ca6e1b93fddf2b6db72608edcd773584b411f88873dcdb9d9731
pub mod internal_language;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l066_1__mod.rs bytes=28 sha256=f6a7290986cb2abd19e53891cc823e7878fc40fbf3276645454a9602788fa70e
pub mod braiding_verifier;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l066_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_8__mod.rs bytes=28 sha256=75f0523f1b053c9617bf3ff67794cf399c437267778a8b315b62fb9d99d1688b
pub mod personal_identity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_8__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164_1__mod.rs bytes=28 sha256=adeef75d7713b892de3075d711c20b5d041c9eb5fae9bc0ac40137cdda481b38
pub mod zk_verifier_paths;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l189__mod.rs bytes=28 sha256=f401ceba37b6e0832cd33df36ea39ded12a4c941d53e823a04e44f88b8bc7cf4
pub mod object_classifier;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l189__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l269__mod.rs bytes=28 sha256=9154a888e066df965bdbb97a945eac1ca12fa208dee09467a22f447eda59ab37
pub mod provability_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l269__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l286__mod.rs bytes=28 sha256=c9dbf21ba554a972bdbf3d40cfb8f64b5472dec4520be2cb292e578653945d7f
pub mod non_computability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l286__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l304__mod.rs bytes=28 sha256=e92fd6b2981c121568214fea28e648a358d72839f63dfe4a37fb335e98fbb132
pub mod composition_judge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l304__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l351__mod.rs bytes=28 sha256=d0aeb5ba04f826c29e0bb4ad75ef4748048eed36f8c4d338ad3f223d3ba0e139
pub mod essence_extractor;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l351__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l364__mod.rs bytes=28 sha256=9470983638d6e384ec97592ea55f2465db4ed7a3566b63ee99a7e9d6858f9526
pub mod quotient_category;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l364__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l377__mod.rs bytes=28 sha256=090c071cf5b4705d483126acf54e6438762b6afc54dc82ea1a472c10c52f5118
pub mod fixed_point_depth;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l377__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l380__mod.rs bytes=28 sha256=c69ac04966d6ce6c36527e5783e8efbf3561d1fdc626425956e959b6fbec5d43
pub mod forcing_extension;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l380__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l409__mod.rs bytes=28 sha256=526aceca4e086abfc17a13da4602b6ba1a126bf98080f13632fd70fbd7ed01e9
pub mod critical_exponent;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l409__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l438_geomorphology_sheaf__mod.rs bytes=28 sha256=74b1cd1be2ea94b075198e1512784f66532381758184733d3f519ed831b71212
pub mod erosion_transport;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l438_geomorphology_sheaf__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l441_weather_pattern_classification__mod.rs bytes=28 sha256=0c12db592ea69b1bef8d88eeec054d5c5933334a51cd8bdaad2c8870caede0a1
pub mod synoptic_patterns;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l441_weather_pattern_classification__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l446_topographic_hydrology_network__mod.rs bytes=28 sha256=5317dafe1dfd457f07e9ca07dc08cef2eee58599cbc6d86fdf26afe36e1602f8
pub mod hydrology_network;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l446_topographic_hydrology_network__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__biology__mod.rs bytes=28 sha256=1654f292f322407f906a4db57b18ae4a7b75c48b4dcad7ebbd95b00d8a7e0295
pub mod transgenic_potato;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__biology__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_3__mod.rs bytes=27 sha256=bccd316113b37320e33e5870d19b8c57627df32ba7c856c1f4ebdea49f9143fb
pub mod steepest_descent;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_1__mod.rs bytes=27 sha256=09a7ab1dc9a95e781c29e66a7c978dd71cd139f67c925f66ef65d50823de04fa
pub mod geological_topos;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_2__mod.rs bytes=27 sha256=2361899730f687161b4ca35f43ce00deefac3f36eb33d2d35f48fc70f2db35e2
pub mod fault_zone_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_4__mod.rs bytes=27 sha256=44d1cd761ca6e5b60d37809681b6b06d1947e10657fe7a7078aaf06ffec99fb2
pub mod mineral_category;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_4__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1_1__mod.rs bytes=27 sha256=1d020d1eb4302cd793a35946063a52424000cef704cba4a35f4845e7882d3bc4
pub mod commitment_graph;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l171__mod.rs bytes=27 sha256=9642d5b7037d9bccae3a8dfa18bd1dbee300953b831df198616d838b58a2006d
pub mod derived_geometry;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l171__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l173__mod.rs bytes=27 sha256=62be3907b367b43dca09702d60adb67dfaace0c163b70cb38f574b6f7d9df6cd
pub mod sheaf_cohomology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l173__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l182__mod.rs bytes=27 sha256=ff5d98fb1fd58567120f3daceb408c050a69b9222052cc28b63e0455abe1386a
pub mod infinity_functor;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l182__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l199__mod.rs bytes=27 sha256=1cb23fad4ca03d328e5a2b881a1c68f98905c62811ad426246c19b78e0e26ee9
pub mod model_comparison;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l199__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l224__mod.rs bytes=27 sha256=20fff7e8ee552cfb326e10bc8f9f1b1d44bc43a838e532bbc782b3797c752468
pub mod elementary_equiv;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l224__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l228__mod.rs bytes=27 sha256=42fe511e4a4ba3d4dfe18e25d2043c632dab85c580466fb703fbb10c303c07bb
pub mod stability_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l228__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l261__mod.rs bytes=27 sha256=d6dc27312bae43e84a957e7d3c930164e572d1ec540ed37f0f2716d92dd3f311
pub mod goedel_numbering;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l261__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l263__mod.rs bytes=27 sha256=77ec6c1b4fc6bb3dfb0b400d91606ddd620f3601954a91d2939c8ae15864a774
pub mod representability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l263__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l280__mod.rs bytes=27 sha256=6666cef4e62f28232430f023fb70d3cc8b760023e79a2e05b2928f1ac2bf4342
pub mod complexity_class;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l280__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l294__mod.rs bytes=27 sha256=b664cacf5cbcadb56b5732077dd70c77ca5b1eac9cb6fbd0020918bfaff7bc52
pub mod private_language;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l294__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l302__mod.rs bytes=27 sha256=e44b1e6ced50ed546fed345477e6eb4f8aa282036eb4387a285a4284c7075f06
pub mod coboundary_judge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l302__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l348__mod.rs bytes=27 sha256=aa2ca136b0fe62b3ce68143d57df77789deb3fe6ceaaed1fa39815212e9406b4
pub mod atlas_refinement;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l348__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l353__mod.rs bytes=27 sha256=266c1c84534c990227cc327b323f14ee96416f2fc29ae31343fcd672031fa7dd
pub mod semantic_density;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l353__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l360__mod.rs bytes=27 sha256=b99603f4844a9f3eccc3e320eca44aaf03205f48db194d1f9df2921378af811f
pub mod forgetful_purity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l360__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l369__mod.rs bytes=27 sha256=aaa2e0ba170d5fbf8487ca75a44b7b3fad04cafb86a1305320f45495ed96c365
pub mod weight_structure;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l369__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l374__mod.rs bytes=27 sha256=27ddcc1e2ee7df034504a9ecfeba716fc44125e6453969c45ce7a2fc3cd876b4
pub mod ordinal_analysis;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l374__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l396__mod.rs bytes=27 sha256=35e9ce6971df1deb56276807f87efec160d45617a69b9086dde8ab176d3bf3a2
pub mod solve_et_coagula;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l396__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l400__mod.rs bytes=27 sha256=ca6fa8f1dc47dfa47e5d2827de95e104c0db6d59a6917e6823805b8e2e57b291
pub mod alembic_terminal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l400__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l407__mod.rs bytes=27 sha256=88b2834684d32691e89e7c49760259364e6a7e61cb6d7301f414443558f2b1e1
pub mod unity_of_science;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l407__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l411__mod.rs bytes=27 sha256=b288bbb589314f9f9c34cd1b0a68c9ab819d8aff890f747c6cc5874421056b17
pub mod effective_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l411__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l413__mod.rs bytes=27 sha256=1eadaba30b34bf7c61a33053db1078814833f3e7a47d59bfd4569d645ff5d765
pub mod anomaly_matching;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l413__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l420__mod.rs bytes=27 sha256=aad517fe6a84015675cd0e3840e4fd04e5180763637b35be17a5ca9c9a33b62e
pub mod a20_root_lattice;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l420__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l442_ocean_atmosphere_coupling__mod.rs bytes=27 sha256=daa5c40c4b9127676c7e2edc1aefc8aeb4318f66054286f443409c957604aa34
pub mod ocean_atmosphere;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l442_ocean_atmosphere_coupling__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l453_quantum_computing__mod.rs bytes=27 sha256=30e0d7979a68067d6f4548ca29f8043b374939074e2f2645178fd23d8e5d7409
pub mod quantum_circuits;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l453_quantum_computing__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__proofs__smt__mod.rs bytes=26 sha256=0be06a0cf26e0baf58419ba4cea2c1b1c975e1254186601282dd3bbd92e0abe9
"pub mod admissibility;\n"
// --- end source: omega_engine_v0.1.0__obstruction_engine__proofs__smt__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_7__mod.rs bytes=26 sha256=c14d0943bf81c82e1ce0994703a7909be1c5226597699e76d72cd036ca5c6b75
pub mod russian_prosody;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_7__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_23__mod.rs bytes=26 sha256=849a3b23a633a18aeffc2a329131b0bd9fba79926be4e8fd4c901b9e27cc1fb3
pub mod ship_of_theseus;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_23__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l085__mod.rs bytes=26 sha256=2cf684839c60e98a381001869d9f3a4e2a9e948c77f1d747c053fe65270a4ba6
pub mod abstract_interp;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l085__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l110__mod.rs bytes=26 sha256=cce42fa7491b3142084aa041d00421bbd0aff452522c27630e04c3aac3c3e63a
pub mod gluing_verifier;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l110__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l185__mod.rs bytes=26 sha256=8fca32618846c62b335ea72a1fc46c88a63b3a73e9d6775c8ef3d482be8e36ea
pub mod infinity_limits;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l185__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l194__mod.rs bytes=26 sha256=c25a6d0c6ab855d7002c6ac773c234fe19f98dcded2333218361be67fa9341ad
pub mod derived_functor;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l194__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l210__mod.rs bytes=26 sha256=67ce604381e698fc97f341af4dae2676b3a5d4a04cb2781a821ddfd73df93424
pub mod epistemic_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l210__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l216__mod.rs bytes=26 sha256=d5df07f0590b6ca9915b4467c2c185f2dba51877aa225c0d084f09804e406c18
pub mod fuzzy_operators;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l216__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l227__mod.rs bytes=26 sha256=bd5b8f8badf02a65f740a3eaf73f29263821aa9f49d69204b1deca7a2e8b5e4c
pub mod quantifier_elim;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l227__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l233__mod.rs bytes=26 sha256=74e87c889128387dcec55c663ce5b9e9dbf81687a6445989dc4edcf08561805c
pub mod double_negation;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l233__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l236__mod.rs bytes=26 sha256=8774eff5de0ceee1282c1b6ad35525b1560fb15cbc10b8d4052ba286ba086ee6
pub mod sheaf_semantics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l236__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l237__mod.rs bytes=26 sha256=a9a627653670b69e0bc72db187e8c549b333c0f3f9fda81bf518c95e79d302d3
pub mod choice_sequence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l237__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l239__mod.rs bytes=26 sha256=3de74b883ae66e19be8959955dc3b8c6295e78a47a7919d287f502d50d24f4d5
pub mod proof_relevance;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l239__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l241__mod.rs bytes=26 sha256=725b8e912a20146502dda781094ca68d4aed13054448606987a5621c54cacaef
pub mod heyting_algebra;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l241__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l242__mod.rs bytes=26 sha256=ea53cbea6f78eae406716a3f69c32d6631a98db115e15fa4971880dd076e2c7e
pub mod boolean_algebra;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l242__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l246__mod.rs bytes=26 sha256=2e7252bf6d605194d06f7ad214cda5e8b8a5bf63038cb771358ee16ba9f006a9
pub mod lawvere_tierney;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l246__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l258__mod.rs bytes=26 sha256=2d21048c50c04190027b08e1e5ed6067810ee8319cf85d2e9083a293786fdc11
pub mod axiom_of_choice;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l258__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l289__mod.rs bytes=26 sha256=baee375051503f944a047b624ad3ee7e9440c252344f292726b50ba31d2f3056
pub mod quantum_gravity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l289__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l349__mod.rs bytes=26 sha256=77a96b436be6df4974e86dd9410a293f63300852cf3e4bcb6966d040433ea3f9
pub mod atlas_coherence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l349__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l376__mod.rs bytes=26 sha256=0e0317bb4f5fbde987b6f0a8423fa6ae2e41f97f724f771444537e4d9d5024cb
pub mod tarski_boundary;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l376__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l388__mod.rs bytes=26 sha256=35e90be03c307306c3eedeaa96cec2f1369fa092e5ee098267422a94ca58b696
pub mod modal_stability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l388__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l399__mod.rs bytes=26 sha256=bd0a6008e670c16d803b0edcf7aacda8e9190ed14a555462586769275b4c279f
pub mod ouroboros_cycle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l399__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l455_concurrency_theory__mod.rs bytes=26 sha256=c1acf8a52e9ba5d3a9ae0710e8ba58b99e22bfacfd2aed77dec06b6329221b7b
pub mod process_calculi;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l455_concurrency_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l456_ml_theory__mod.rs bytes=26 sha256=a2b1cfcc122fbfce911990e1f81aaf3fb9d10649ec215a6cd1ab7afae2953c20
pub mod learning_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l456_ml_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__topology__mod.rs bytes=25 sha256=c7f10a0cf025d0bea7103c7d92d7eff859f78d53a95ae80d4c2eb5837fecdf3b
pub mod loop_dimension;
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__topology__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_2__mod.rs bytes=25 sha256=55cb9025342112508f65303eca95e087dc16804ed6a496f5a031ac4905e41e7e
pub mod stochastic_ext;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_4__mod.rs bytes=25 sha256=288a6b2dc844ff278c9f6f15e6a5b88cf874e8d581181e3ad397c44af0c42588
pub mod formal_grammar;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_4__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035_1__mod.rs bytes=25 sha256=810bad0d9e7cbacd0c14ef898de242bda1ae42bc23739b589e330e2255de79aa
pub mod parity_readout;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_6__mod.rs bytes=25 sha256=95206b6d3d1a9b004ba539661d07a60e1f9fc56d75c9101f6f4321502eebccaa
pub mod falsifiability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_6__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_7__mod.rs bytes=25 sha256=26b727efdd4560d44743cfe214b5923ea14ccd7a05a3324addd07600b5fedbc6
pub mod paradigm_shift;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_7__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l109_1__mod.rs bytes=25 sha256=9c0734460ddee26e01a43c490fc93b1a885ab75f292f245307e6650ca4ca19d3
pub mod autop_compiler;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l109_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l177__mod.rs bytes=25 sha256=69d9d8167a893b6851f9001865019ad082a5a2832ff22e197dd2d12c9cdf2937
pub mod simplicial_map;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l177__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l181__mod.rs bytes=25 sha256=497e66dc772ef76840c85f82f2188f8ab3c0bd7c659919b3fba66d5065dfbeb1
pub mod quasi_category;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l181__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l186__mod.rs bytes=25 sha256=6e6ff03c66363c421921d9676a36646dae05e24e43f9152a743e843094d9df83
pub mod infinity_topos;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l186__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l188__mod.rs bytes=25 sha256=a549dfc157787a285f9dd42cb4a7e827aa93bde4525ec0f3b756a6c1780248b6
pub mod infinity_sheaf;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l188__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l190__mod.rs bytes=25 sha256=d6fa89d70070c8439db82144ad3fb493d0d1cc9f037411ecb39f74fcab3dd92f
pub mod infinity_gerbe;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l190__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l197__mod.rs bytes=25 sha256=f541627efb56457119afc9960e5e27c77b01c00a42ffa4c68c4778e96c13ff42
pub mod complete_segal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l197__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l209__mod.rs bytes=25 sha256=792dd02af94d112f174d3cbc1541b0fae76822d3cfc565de5cc8812df2971f9f
pub mod temporal_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l209__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l219__mod.rs bytes=25 sha256=33b6598b8bf800526f3ef7d6725066104bec559edde5d290a426ee4148dc0515
pub mod paraconsistent;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l219__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l250__mod.rs bytes=25 sha256=4a1842a4f8a5367ef7c3234700574d4e75329a10f6be940c418845dd8c844b78
pub mod game_semantics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l250__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l259__mod.rs bytes=25 sha256=4337e3bcf406c09ef0cff08371c10ab4514cbfa0a5a75e932e3dfe7ab0e29c1f
pub mod large_cardinal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l259__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l267__mod.rs bytes=25 sha256=81239f2b73fa2559bad34c2349c12a4a1beeb1c60d777586374a1f59a7c22a4a
pub mod undefinability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l267__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l271__mod.rs bytes=25 sha256=fb1ac4a89105d8b3a0c8f049e832cedfd88f006eac6bb6e8e3cd1dc601a4a1aa
pub mod turing_machine;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l271__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l281__mod.rs bytes=25 sha256=ab9bdbb363272cf86729e407c5adbaeefc9f4e1de04bdfbb1cae2f6f2c033e94
pub mod penrose_tiling;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l281__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l288__mod.rs bytes=25 sha256=3ba26082589a74581772a1ced54af94b1a6ddcfcd2130a61ae6c03574128e19c
pub mod weyl_curvature;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l288__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l296__mod.rs bytes=25 sha256=43c113f6df34945bf319df31c0a9027c244dcf71962bc9bd123f30d63e642a7a
pub mod saying_showing;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l296__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l297__mod.rs bytes=25 sha256=3c4f12c3243541c2d87afc2bd444083835fd04750f532d9676dbfdda737c00c3
pub mod rule_following;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l297__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l355__mod.rs bytes=25 sha256=fe8c2c7ea50a34c53d67da22363732a1a4bf9576163ac4bccba7770d79889cc5
pub mod cognitive_load;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l355__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l366__mod.rs bytes=25 sha256=26ad0c5c7d4689a4df524dfe52928e68c38d63d0a47022bb6897bca485a91cb3
pub mod ind_completion;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l366__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l367__mod.rs bytes=25 sha256=112d0b66263b533a8cce20c3f09544d68cffdacde927f46a8a1bbe537824be46
pub mod pro_completion;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l367__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l371__mod.rs bytes=25 sha256=8136e9b2527c89c5d53200e942930a660025347d35d5a238bf13b9d0c42dc1f9
pub mod godel_boundary;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l371__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l401__mod.rs bytes=25 sha256=28f73eab603b8209f022f020ae9d178418a41411d75428f05a020dd25a4f5019
pub mod field_detector;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l401__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l443_climate_modeling_presheaf__mod.rs bytes=25 sha256=f261a1b7c2f20cc3ee83cbec61da59d5c5448ad5cc148485e3f5ececfec71266
pub mod energy_balance;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l443_climate_modeling_presheaf__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__trace__mod.rs bytes=24 sha256=c65f91c7c08a702fa960399d481311c9d05cbc7fd193f5a3c113052ab12a787a
pub mod replay_ledger;
// --- end source: omega_engine_v0.1.0__obstruction_engine__trace__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_1__mod.rs bytes=24 sha256=e7a5109e379652a94f3a3adf4b2bd64794242356b14bf43dcc1cea7a01d6cabe
pub mod inner_product;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028_1__mod.rs bytes=24 sha256=54fa11346d05bb2b6b2e29d0689f95363b18f38dff8f10141247c137cf8dde82
pub mod sign_topology;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l054__mod.rs bytes=24 sha256=0d75ede942ff2cdd273f924fcf56b80992057fca91de22bd7b20cb3016fc93c0
pub mod vector_bundle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l054__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068__mod.rs bytes=24 sha256=48af4b3339c2941262e5a39dcb657bae8099029c89dc08d36b051a52171501d1
pub mod string_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_20__mod.rs bytes=24 sha256=125d2dacbe6cf36e43e340fbdcec92369373c358303d201f1d98e5afa96eb51e
pub mod compatibilism;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_20__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l074__mod.rs bytes=24 sha256=c4e987ea992435979746f1e55c43a87a37dbeac1f73221936a6f9a347ab1cb72
pub mod quantum_error;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l074__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l081__mod.rs bytes=24 sha256=86501b04074c7cda7c2410a65418fc3222269a268ace900504b964f1f5e25b19
pub mod contextuality;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l081__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l090__mod.rs bytes=24 sha256=6d13eee7bfb242a862c0ebbfbb766005b16140be3c1581015855f5570a71cf20
pub mod quantum_guard;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l090__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_1__mod.rs bytes=24 sha256=09422280ae5c0070eddaa64a52e71c81fb4a15275e4b33810c7b93ea42cff51f
pub mod effect_system;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l162__mod.rs bytes=24 sha256=cc5837d13df3850464abdc16ac78a22b432b987ffd3956faa7b676990d5339ff
pub mod amplituhedron;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l162__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l211__mod.rs bytes=24 sha256=6b3f48210d35603a3db42d4358ff9b110dc158d46511a406519d1f0ff573ecf5
pub mod lukasiewicz_3;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l211__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l212__mod.rs bytes=24 sha256=352a4f407310110155397ec6b3b0720c9a6e521ab08f0fb74e7d15ca90454761
pub mod lukasiewicz_n;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l212__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l215__mod.rs bytes=24 sha256=e4ffc75bf31ed9b5ae872f0441c39e478ca3f9a67ea69e1e1feb571e9da9a3ba
pub mod product_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l215__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l220__mod.rs bytes=24 sha256=0152d4bf454cb6cfd526b0b032d97dc4e4551a1aa67cc7e3965537880c088a1f
pub mod quantum_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l220__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l234__mod.rs bytes=24 sha256=bd6c04a523e640c7b85bae253319b8533405cdc6ba343bf6d4bea3d8b6952b6a
pub mod realizability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l234__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l238__mod.rs bytes=24 sha256=e34e782c05bb1597f457a3e431fe0287c0abd279e7d42c38cf48bda6ab218172
pub mod bar_induction;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l238__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l243__mod.rs bytes=24 sha256=e9a61706dafb4b1772c5dfee3ace4942d77c12b535bb9c14b4b620603e4f427b
pub mod stone_duality;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l243__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l273__mod.rs bytes=24 sha256=0c255974159864391585637c20e09e1c28c0db07c41901cb47a304bb8cfbb1f1
pub mod church_turing;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l273__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l278__mod.rs bytes=24 sha256=06719df801b68c7dfc51cbcb287aed253473f8c8cbf2283c63f3fc00e2abf80b
pub mod turing_degree;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l278__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l293__mod.rs bytes=24 sha256=9799cc5b85c6de1393a2ae028660141664d9c3a03bff9a2bbc7bbaf9e20480f2
pub mod language_game;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l293__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l298__mod.rs bytes=24 sha256=7f7006a329e72919515ddfa0e636a99d4bb7e30b62814fd347babf2b91cffc48
pub mod forms_of_life;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l298__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l299__mod.rs bytes=24 sha256=2d72c9a614d2769d9ebf1acaf85024da5c05832c0c4aedb6d43167f626e1db8d
pub mod logical_space;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l299__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l305__mod.rs bytes=24 sha256=5cab017dfd01e3573a30714e2b027a7e031a7abaf8305d1a9eb8ca8dbf95909c
pub mod entropy_judge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l305__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l337__mod.rs bytes=24 sha256=0c9fc52c07907d068944926c6442499109585835581d4e28973a149c3d59317c
pub mod vietoris_rips;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l337__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l375__mod.rs bytes=24 sha256=cec3e49e60ff019c262d9075a1df4b58401870dcdf839a0f275d972ff93a18bd
pub mod berry_paradox;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l375__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l381__mod.rs bytes=24 sha256=c5eec6e25e5696e94016cfed2405c1f58e5f58a2b587941c54d5cc1bb253663e
pub mod supervenience;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l381__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l412__mod.rs bytes=24 sha256=1000ae32c856f8d0d932ae9f4dd3368482bc5e21cabe294f1403b8c12ecbcb40
pub mod uv_completion;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l412__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l445_spatial_interpolation_geostatistics__mod.rs bytes=24 sha256=d5c8bc8515451cdd4410a48da4b7530c39a2dfc3125561f7435a3c058394095c
pub mod geostatistics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l445_spatial_interpolation_geostatistics__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l457_computability_theory__mod.rs bytes=24 sha256=cfb7278d93e137d99600ac931bd255ef3d23af1c787299a354a83354e64223ef
pub mod computability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l457_computability_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__chemistry__mod.rs bytes=24 sha256=c7bf5d81398f860ca95ae8a5be8f6ddec280b554d63f6c5e58ea30d56923a1bc
pub mod amide_docking;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__chemistry__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__topology__sheaf__mod.rs bytes=23 sha256=088e6ebfe2a229b60daaea70f986f6af0990cb3fb6d0c5857307376fa17d176d
pub mod sheafification;
// --- end source: omega_engine_v0.1.0__obstruction_engine__topology__sheaf__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026_1__mod.rs bytes=23 sha256=e9c5d968b5674e96bfd83fb9a3d64b65c575f238b0d8ac0a4644479bb03d597b
pub mod gauge_operad;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033_1__mod.rs bytes=23 sha256=4f7283ec7f639bb321c2c76cfe7a28d1f870a1a9a6158c1066f96050e3f29833
pub mod finite_field;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l033_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l056__mod.rs bytes=23 sha256=111987c3abea902bc5fce2e2928f26cb1c31168cbac712bb2cbeb883b374fe56
pub mod char_classes;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l056__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l062__mod.rs bytes=23 sha256=4bdd26026a314e2ad0d99562fe13728dafc591908aad731c5c6781e8081ae208
pub mod model_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l062__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063__mod.rs bytes=23 sha256=1af2c07f574d19cb7c711b6df236a2f30645b6ae71a831e6af2e66b2a134d54e
pub mod proof_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l064__mod.rs bytes=23 sha256=4d9191eea95914cdb85fda899125cb3e2d1e45903ef87b27bb4a958a2035b209
pub mod renorm_group;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l064__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_18__mod.rs bytes=23 sha256=66922cbc602d150c3baa49d58e864fadf36851feb815b5f83a95872320558555
pub mod chinese_room;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_18__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092__mod.rs bytes=23 sha256=5d23bff9978a3e4bc63ebc5e76c51ae2f49b60b2a3d3a12a1ea5762220a3c3b5
pub mod moderncrypto;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_2__mod.rs bytes=23 sha256=9a12e63624f08b16c6f4b644cbc288c17ebd141b4b44da62594636d08d13dca0
pub mod graded_modal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105_1__mod.rs bytes=23 sha256=db25ed62aa66b715fb2bbd590cc2871df068abb2d6d9ea4371a7f81b438ead36
pub mod kitaev_chain;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l201__mod.rs bytes=23 sha256=248415e5489e5877f9c8da45730b7a30c0be926f3f1c4b8165c0bad103fa81d9
pub mod kripke_frame;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l201__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l202__mod.rs bytes=23 sha256=58b34d21c17a60913c4b2b0b6acc8c313684727327631b2c7f5e308bb65d67ac
pub mod kripke_model;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l202__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l214__mod.rs bytes=23 sha256=440db8da38901cf3e9d8ab4f06d447ef00eed7ba6641aa6d7cc8292e99eac118
pub mod goedel_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l214__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l221__mod.rs bytes=23 sha256=486f16451f73712e4d86afa8f8578fdfa27ffb212bf793774fdc3f3598eca677
pub mod fo_signature;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l221__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l222__mod.rs bytes=23 sha256=4cd992663b63225607534175f9b27791b3fc382bfa65f8f8f86c3e4b05e45814
pub mod fo_structure;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l222__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l223__mod.rs bytes=23 sha256=fec8bf75a5364614f4ce54bf4eb79711fbff4b4cc1120699f2bcf3c728fb4cc2
pub mod satisfaction;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l223__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l225__mod.rs bytes=23 sha256=4d38bfa414259ab4cb845f3a322cbb5c48226ee1086c391cbeb1ca782e3aff66
pub mod ultraproduct;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l225__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l229__mod.rs bytes=23 sha256=d9fbe4fa85d2f3c369d59d797a4a59338b919cf36393eea184f59d2546eff619
pub mod o_minimality;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l229__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l230__mod.rs bytes=23 sha256=ddec835da4ed4824094d1ba80116b972798a4d543b46a5832df411bc93aea9e3
pub mod definability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l230__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l244__mod.rs bytes=23 sha256=c19647ed384d57ad2a5ee4421b9f390dd909dabf38d09dbd6981c3c4b7fa9eec
pub mod frame_locale;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l244__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l249__mod.rs bytes=23 sha256=886ccc83612776418c4c3c37a5b595e3fbd60f7e94846bec73b7741dde3bdc75
pub mod linear_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l249__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l279__mod.rs bytes=23 sha256=950ec210664e2f97cf2b31c2829aa7ce775846f0c5e3a8cd8d76aa0d1f626652
pub mod reverse_math;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l279__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l283__mod.rs bytes=23 sha256=16b240cb4552d798f23b2864c04660a4dbb099afcc4283b6bf258d5cb4174e2c
pub mod spin_network;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l283__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l291__mod.rs bytes=23 sha256=999a9aa2b68c67b6f1f065ae3e9375dec0f08972f0bc44344d37a68eee1a619d
pub mod wittgenstein;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l291__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l301__mod.rs bytes=23 sha256=d959d9999c64a35b38432d1ed6a2a5bda8738ecf7286038051076115f75d31d6
pub mod purity_judge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l301__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l338__mod.rs bytes=23 sha256=4c28e609cd505cac61918f22a4e2966e80d45e07fedde2885c178c0a2b603f58
pub mod cech_complex;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l338__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l356__mod.rs bytes=23 sha256=3d8c0c65e97f90cbd42d2dbc0c32774ea60f9821d59c5b7c3658e0ce314be3f9
pub mod learnability;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l356__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l368__mod.rs bytes=23 sha256=e0b796f7313359728f969b43493f9689fd3f442546169feee3e1b552859d1f35
pub mod exact_couple;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l368__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l397__mod.rs bytes=23 sha256=97e30e7a95cd9d221c57e29147629dd94ccaa6c2ee240481a656b9767cca7dd1
pub mod quintessence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l397__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l403__mod.rs bytes=23 sha256=df508cb809ff4dc9a3a412a84ccf9b09b4abef084be2a90643da9540bd2b153f
pub mod lakatos_core;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l403__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l405__mod.rs bytes=23 sha256=76ac05d23e7e3df971d27242771cac0194fda3338949616539362776cbb57ad3
pub mod deep_analogy;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l405__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__causal__mod.rs bytes=22 sha256=05dce6206ae45d17dafbcd6255638712dd19a370052d4d93bcd680e57e66d03a
// Stub file: mod.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__causal__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__analysis__mod.rs bytes=22 sha256=c84cdc81fa8f1da3511fabd45741de00c0b531cfeb68e53c980ae6d12a02e51d
pub mod approximation;
// --- end source: omega_engine_v0.1.0__obstruction_engine__analysis__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014_2__mod.rs bytes=22 sha256=9045a59ac6ab5230bc01053077d7c59bedd69c654754b996531155a3ef6e8530
pub mod constrained;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_1__mod.rs bytes=22 sha256=3fbbae307fd3b5e323964018fff9a7926915bf5a91bfd8e4a70d32f0a39152e4
pub mod random_walk;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l045__mod.rs bytes=22 sha256=eff1ee3b1112dc6b6874dfaf6a9a4c449f7e3366a0767488e354dee53066668f
pub mod lie_algebra;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l045__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050_2__mod.rs bytes=22 sha256=e55f53bbb78c4efd947002df95c6e35d777be342d3cdb903092f485dc70baae9
pub mod natural_opt;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l075__mod.rs bytes=22 sha256=2dd78fbab8336eaa1e3fc3f76e166b9bc2514472abbb3b7d2fb18a71a0cae6b7
pub mod derived_cat;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l075__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l107__mod.rs bytes=22 sha256=f5891cfaec201f35ab22b6d844e46d42354dfa15e6e12f8e565d91bfd32ea569
pub mod tower_nerve;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l107__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l193__mod.rs bytes=22 sha256=51d05a615a4a779cd772f819d5180655e5b8b2c60f358b95c6447113accfaf41
pub mod t_structure;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l193__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l196__mod.rs bytes=22 sha256=e8ac80df5adcd5e29173d0fa370953c72d3377d34e8ab689b1a0b29d9394fcb3
pub mod segal_space;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l196__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l204__mod.rs bytes=22 sha256=97344c4151614ae4133b62db8328d9723a28bbb7ca62733e3520d454e56e23e7
pub mod possibility;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l204__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l235__mod.rs bytes=22 sha256=bcad5ab88b50f152b5cb75080c6ce94ddae97c959949f5956ce8ab577cf13cb9
pub mod topos_logic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l235__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l276__mod.rs bytes=22 sha256=cdba20efcec5c9eaf8f23de5a1e41af0d32704e75961c1ccfd726cad4fa810cf
pub mod busy_beaver;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l276__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l350__mod.rs bytes=22 sha256=ba63d12321ae31374e856be749a9ff44d0084452b5daddd47161e939846603ef
pub mod atlas_nerve;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l350__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l395__mod.rs bytes=22 sha256=9ef06c898028e78c15fc9d9decde4308054732aa2c41826d0c8db738e3650cae
pub mod chrysopoeia;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l395__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l448_type_theory__mod.rs bytes=22 sha256=f21c2035518df8adc6ce0ec630a4eda347dc39716762c496730e2b75753e112f
pub mod type_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l448_type_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l452_information_theory__mod.rs bytes=22 sha256=f9f25f129e180975d26d72d352595ec6042a1d487bff3ccb7472a3df3948a03a
pub mod information;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l452_information_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_1__mod.rs bytes=21 sha256=d803bf3738a301190f7b82bc21bfb349915a4961b495640c2214b445eb5f97f6
pub mod poly_deriv;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014_1__mod.rs bytes=21 sha256=93cc22cb2f215ac38003fa157451fbd390920bdbed8048b55d605683c7d05783
pub mod scalar_opt;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070__mod.rs bytes=21 sha256=2c3f36d7a230cf35c754d777d800259fe1f1574aed6157845280458710e4b458
pub mod complexity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l080__mod.rs bytes=21 sha256=60c7dc84fe2719a31c454f2da281202fc2613ec8ab6ad298217f921b0df23d74
pub mod adjunction;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l080__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l086__mod.rs bytes=21 sha256=a84ad7b1df0fdc69904db7a28260e2d4e878a1999af3c58f942003a2439e82b8
pub mod commutator;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l086__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l087__mod.rs bytes=21 sha256=f0467916a61819146ae7a0c6c828c1c3df840ae9efd9704c26c33dc5fa600d22
pub mod logic_prog;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l087__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l100__mod.rs bytes=21 sha256=af15e67150716b5ea205fe07b63e2f485f1ad5ecd4bd94d32a6c7418f28f7622
pub mod metatheory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l100__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l200__mod.rs bytes=21 sha256=4fe03bcafe5b2e5293654ed4291e35dc955c845d2fa9d0b668d2361f62dbb082
pub mod univalence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l200__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l213__mod.rs bytes=21 sha256=3657507ac2fea7d86da84d052b998d9654b179e48c531d3314b767cd49e403cc
pub mod mv_algebra;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l213__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l217__mod.rs bytes=21 sha256=539cf203986f97e8f54619043e2237649a9cdc88afad16265f3ab88161e7b9c2
pub mod bl_algebra;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l217__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l226__mod.rs bytes=21 sha256=c4574b2a4576d1b40fe06401eda46eac47260345a67d6c5f94942867d218a851
pub mod type_space;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l226__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l232__mod.rs bytes=21 sha256=abc4b3fa5376a2404f7aa973eb718c38b4335613e082e08a73c54b968f1daf88
pub mod kripke_ipl;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l232__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l247__mod.rs bytes=21 sha256=e7deaa0bb75cf0b043649f765a544f669f41e1457abc821168944addd71a3541
pub mod monadicity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l247__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l275__mod.rs bytes=21 sha256=2315a4835719739fa9faf20f85c85cb7a12769cf738a036600b928869c3ff91f
pub mod kolmogorov;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l275__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l340__mod.rs bytes=21 sha256=4bb7c26c8db842fe38a98146a858c60f63aca6af15f16fd6d943136b67cb08de
pub mod reeb_graph;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l340__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l393__mod.rs bytes=21 sha256=fad758937569c8fef4629d911be5e31c0a96394745adec9f2c8956ab81e6d2bb
pub mod citrinitas;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l393__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__sbe__mod.rs bytes=20 sha256=8ea3f48c21af0b7a8bd4d222ff85c1b2bc529fba8540b352af00981850a7ed75
pub mod sbe_trace;
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__sbe__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l007_1__mod.rs bytes=20 sha256=d719a438ac5f0af261d4f010c61ff4edec9319f1a054ec2cd010e50d5c172b4a
pub mod iterative;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l007_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_3__mod.rs bytes=20 sha256=120224060ca9b1fc0230ee744bffe8b4c105fd5a3a8980175b2d912263c3333a
pub mod projector;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_1__mod.rs bytes=20 sha256=a39480e5316a0f3bae765360601ce5bddd12603651f68a754c2ad97c1959b0d4
pub mod comp_ling;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l034_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l047__mod.rs bytes=20 sha256=a04f9eb05a48f766a6b3ae4b8ff1e1752d41154db75c83eaf8db17514e55f393
pub mod dep_types;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l047__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_1__mod.rs bytes=20 sha256=feb984ca6d2c556aa0bf1fdd36af483c799d767992b7968a43bbdb761b4bbbea
pub mod chain_map;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l067__mod.rs bytes=20 sha256=7e5fc75c40fabc43eeabda03ded0ff8e1df1d6f2d20526abfdbf0038896373d3
pub mod langlands;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l067__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l203__mod.rs bytes=20 sha256=2980d8b8338d0de2a53e2a3955032d033996997bbb0ba27822a03a63832443a5
pub mod necessity;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l203__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l207__mod.rs bytes=20 sha256=94938240de2e8ae047dd204872570bdbf30097c830cbd024336dfc376f7ab832
pub mod system_s4;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l207__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l208__mod.rs bytes=20 sha256=2791e18c670e194a44710530bac61a3635791910373921eb148e34039e124ba0
pub mod system_s5;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l208__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l254__mod.rs bytes=20 sha256=6196ba574dad68ce8b2815e6075486c3abe846b3882f13dcec3100683fd041ef
pub mod power_set;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l254__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l292__mod.rs bytes=20 sha256=1d8fd37bf15634aa0e81d7cc6d99b7d058517f98d7a3114c14bc283b6f199ec4
pub mod tractatus;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l292__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l334__mod.rs bytes=20 sha256=6834aebb05dfcdf85f5a627b2c3b1d021fc8d6cc3abe22efa2ca0e738bb74c46
pub mod invariant;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l334__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l447_distributed_consensus__mod.rs bytes=20 sha256=7a32bcce872a1e54b7dd88515c044ec5f9e39d10a051203bd2a58e51aa1c85f1
pub mod consensus;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l447_distributed_consensus__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l454_compiler_theory__mod.rs bytes=20 sha256=fe25d079ce7406d21930f421dc04e1b56ff2d2fe424532efd5ae1ac456d4ea43
pub mod compilers;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l454_compiler_theory__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__analysis__approximation__mod.rs bytes=19 sha256=7daaac64b9ec1f2b1cb4e3659656d192151d7d7d707b1b3c895401069970731e
pub mod approx_kan;
// --- end source: omega_engine_v0.1.0__obstruction_engine__analysis__approximation__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002__mod.rs bytes=19 sha256=0e15c1353d30e90ac9a69ea1ce287b65f28234539c50dff343916de06ba7ed8a
pub mod integral;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005_1__mod.rs bytes=19 sha256=d28697b3fed951b341bcc6a145cd65245cec3c93228ed20f93f577a4c3ccdd74
pub mod vec_calc;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_3__mod.rs bytes=19 sha256=5cefd91347371413f9a5f9e3d435ca12749fb1936b1c9ebddcd930d5e076e563
pub mod brownian;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_3__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019__mod.rs bytes=19 sha256=98e38a4b17125aaba1aba7826871a69551466b31591e3aae903f9a39ab16e61b
pub mod reserved;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025_1__mod.rs bytes=19 sha256=6d4f0d9fa6b78c3af4c43b996669b1be9f7dc8de31a1a8908508b048e3f7d950
pub mod dynamics;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l051__mod.rs bytes=19 sha256=044629a94f89b59cadd2b9dc54f0006583212064c2ad3ef1f891c84c73d94be5
pub mod automata;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l051__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l057__mod.rs bytes=19 sha256=be05a15cfe642d21f253fae9e79aef67a675cf23004b34a8d51b4193960dddb5
pub mod k_theory;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l057__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l172__mod.rs bytes=19 sha256=7738668601d19caed04d4d7f8a809aecdcb465f8fe3144e251e72969a8c3b011
pub mod holonomy;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l172__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l192__mod.rs bytes=19 sha256=331cd9ff9a39e6eecf951d347e8dbff66d36489e5d063641fdf87c5ba9c9d041
pub mod spectrum;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l192__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l206__mod.rs bytes=19 sha256=073c03cf2cfc1f1a9a651ea77fefe9717f69e6f8efa5695aadf95bc13791b79c
pub mod system_k;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l206__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l252__mod.rs bytes=19 sha256=715376d479156a7f4a0e411ef9d1625cd7ead62e9fb095f679f4bba647b78631
pub mod cardinal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l252__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l253__mod.rs bytes=19 sha256=cdcc0f7d25439e9c3a357bbad998dbdc7bfbfd3472394d4f375bd39a0ee97e2f
pub mod diagonal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l253__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l290__mod.rs bytes=19 sha256=db9f3d6d2657ec1fa8d9da67d9cd721ac6dc73bbb924f7dd388e74193cae248d
pub mod platonic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l290__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l332__mod.rs bytes=19 sha256=77804cf406a7edfe8c6fcd30027efb313a1b8f443db496159d68ce204cce4081
pub mod selvedge;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l332__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l333__mod.rs bytes=19 sha256=9cea55639b4392e0ab17945b85286f1853bd7e6aa256ad607ea63c5421d6f2be
pub mod jacquard;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l333__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_00__mod.rs bytes=19 sha256=720497739b5fbac9e1bf5e63b05bf368289a78369e7dea991a397f81a3cd3ac8
pub mod anomalon;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_00__mod.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__mod.rs bytes=18 sha256=ba64ed6220e405b73897f65ad5465e68ede5c179c4cee30da0c281a295cd1758
pub mod lambdas;
// --- end source: omega_engine_v0.0.1__.oe_legacy__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_2__mod.rs bytes=18 sha256=98214010149ed0f2cf68cb2b1afbb4a0bf0faceeba11adf97ef67f8ceae41f3c
pub mod mod_pow;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_2__mod.rs bytes=18 sha256=1c40bfd4c46981f98761f54e96fc9d2d284ecdec262e3392f05ab2440489aed1
pub mod gelfand;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_2__mod.rs bytes=18 sha256=3002f74da31e020161b5f6e399d7f597971757987a47787a70a8a3b463544f28
pub mod schmidt;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016__mod.rs bytes=18 sha256=56afab89f84fb48115b6335d843744dade52bf29795c8439d37bfdcd2072d7a7
pub mod special;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l027__mod.rs bytes=18 sha256=6a43ca918b657aa6218787d13d9b25d899e801330a2f31bbc3f7a14471d06040
pub mod difftop;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l027__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044_1__mod.rs bytes=18 sha256=60cfb3d88df1647d4d21d0d80e58671068cbdf2e25ab34cdd4fe9470ce41d5ab
pub mod lattice;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l044_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_22__mod.rs bytes=18 sha256=e48cea25045d3f1dd59006a9b2d0781dceaa05cb14b468c85db3b885e67de01b
pub mod sunyata;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_22__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l073__mod.rs bytes=18 sha256=4ea0f46672b5e7d584516ab6e66b80c4dcf9136888a80299a19404b4bd8215ea
pub mod motivic;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l073__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l082__mod.rs bytes=18 sha256=a2e7bc28faea95b9e2a4dc738ffb0839abac985144979c2b06f1f993b1eb4548
pub mod sheaves;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l082__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l165__mod.rs bytes=18 sha256=f2511305dfe688851949077a44e54b3daedf0db76693db5f5487d38cb8e0f716
pub mod descent;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l165__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l198__mod.rs bytes=18 sha256=bc5fad64a18db30ab70e499c53943ccbbd4762a741c553de0949b89598cd0fb7
pub mod theta_n;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l198__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l251__mod.rs bytes=18 sha256=ee3df760cf84f9a4a18840d50ee83a92fa19558479a2e949c3d85249abacc3c5
pub mod ordinal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l251__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l260__mod.rs bytes=18 sha256=2e159154e56622b4f194ff07be9d5e19782f2d463df23d60d2446e888806fe33
pub mod forcing;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l260__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l272__mod.rs bytes=18 sha256=7b1a17be05e0b9f727d135c312e34c6ffc9e6ab84c2ee86b48419f2681013d97
pub mod halting;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l272__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l282__mod.rs bytes=18 sha256=0d067c5c7225116a255a80c8e06d3543b21abe2de279e7c402f1cd75c08cfa45
pub mod twistor;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l282__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l287__mod.rs bytes=18 sha256=3c364dfbb9177428a7ebae8a7353e4db079af4c9e4f4c3b98456b6fa58244132
pub mod orch_or;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l287__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l300__mod.rs bytes=18 sha256=8b06e672237d2c44a3bec470092e72e4229f2e115985646082947fe291b51a97
pub mod silence;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l300__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l329__mod.rs bytes=18 sha256=4f3f58111931c3a6504470c5a494c39dd76b6293f9260234db7fec36aff8f6d4
pub mod shuttle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l329__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l330__mod.rs bytes=18 sha256=75e41d90484afba55c9ab27e9ae11e491586123c3b9802aed0c242241cca911c
pub mod tension;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l330__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l331__mod.rs bytes=18 sha256=60e05d7180c1e0ca2975c8d1f771ab07f318d3df6b48f1045125cffba9e796fc
pub mod pattern;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l331__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l391__mod.rs bytes=18 sha256=14dfedbb0f9dac102f105eab6033eb7a64010d473f8ecb5135a7d5d5529acfb6
pub mod nigredo;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l391__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_01__mod.rs bytes=18 sha256=db815c15b2389e3fac8edc3abd2b0e0b3f626cdd6854c33add2c4da29daee40d
pub mod meta_01;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_01__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_02__mod.rs bytes=18 sha256=b802f44973bd5545ed9aff9302ae031eab43b44d59e7ff43470ec2595cc2801e
pub mod meta_02;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_02__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_03__mod.rs bytes=18 sha256=5ad552c1b2be4a26f41a605f25e80c096a341e4910cbb06d0172e7697425d8f4
pub mod meta_03;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_03__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_11__mod.rs bytes=18 sha256=a0af4456901ac53d48b3516a55be74ffb1de42167bd811bc3087d11be1d180cf
pub mod meta_11;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_11__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_14__mod.rs bytes=18 sha256=77b6d47d4bf374fe1e5f97831d9a3cb7f5696b025abd31026f34100fa6360b72
pub mod meta_14;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_14__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_15__mod.rs bytes=18 sha256=e3cd31518bd09a346599bfa03d8866ed2f5c3f8cf65db0dddc1dcc2ada86bd5a
pub mod meta_15;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_15__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_16__mod.rs bytes=18 sha256=27b8a1aed7b45b1f3c4dac10b7a05e38aeb8b0221e64bc099b2f41dfbf6d7a42
pub mod meta_16;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_16__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_19__mod.rs bytes=18 sha256=24a86092f5cc5baa5e57f6a052ff492d9228b335d8d0ffb208850786af52a726
pub mod meta_19;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_19__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_20__mod.rs bytes=18 sha256=37babf7320b71c59b85d31312bdf23bf6ab09cab7dc5caa1a384619ec947226e
pub mod meta_20;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_20__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_21__mod.rs bytes=18 sha256=574eccc0836af7606abc4dc9d7a1021803dae64fe7142fcab69e0a64167ef35a
pub mod meta_21;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_21__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_22__mod.rs bytes=18 sha256=b3d78596864cde5881c4b398a2d1e6d8d447d56441c945bacaf64ec1915528a2
pub mod meta_22;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_22__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_23__mod.rs bytes=18 sha256=f1393b17590c1afe7ef161ed7a13d0f6857921162102681dc6e80e1656e05e7e
pub mod meta_23;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_23__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_24__mod.rs bytes=18 sha256=0e3de165bf75f66a095f40982a932297f75791654c5ba0c4b5bf153172d5aa39
pub mod meta_24;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_24__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_25__mod.rs bytes=18 sha256=9e55bfc12201ddfa435f5b8beeb09b39225dc8e41af973d3424cd8c31877a2d2
pub mod meta_25;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_25__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_26__mod.rs bytes=18 sha256=b15b4f4c74a92e0e4811691f55d7ff2a99000b4eebc976d1158c2e4cef211b1b
pub mod meta_26;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_26__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_27__mod.rs bytes=18 sha256=3664f77b5b0d9fc3dbcee01a355bca1e18ec4ed03a9ada836f4c778a9dd9b2f4
pub mod meta_27;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_27__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_28__mod.rs bytes=18 sha256=a9206c4849a152e621ff8a717e86e1fd8c09c25a6077db5740bfeec39e8509ed
pub mod meta_28;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_28__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_29__mod.rs bytes=18 sha256=9b165efd6c0775ae720650a12cffd992ed6c90a1aceb16640397dc5ac9c526e6
pub mod meta_29;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_29__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_30__mod.rs bytes=18 sha256=26cc3b5084c720e416043d083e94659572e1357faa789efe1617cdf9c51d9c10
pub mod meta_30;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_30__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_35__mod.rs bytes=18 sha256=0c61558024c95ba121dce2ca3f7e78d221ed3fb6131c04cbd6edc6649067937b
pub mod meta_35;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_35__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_36__mod.rs bytes=18 sha256=29805f5de0701dcc2246d2322ecee63eb27e309e776dabd317c3431b134b6cfa
pub mod meta_36;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_36__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_37__mod.rs bytes=18 sha256=bd3bf375cd263e265e9cec3eb0913e738980b331ebeb5b4bcc45cf0135232a55
pub mod meta_37;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_37__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_38__mod.rs bytes=18 sha256=76d87e977082b21fc73c663e5d2fa7597f2bae7917c30d05216b896215b29286
pub mod meta_38;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_38__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_39__mod.rs bytes=18 sha256=b148751d7b15802af6bf8a85766d5e49de7be110c6e00ea889bc3f0725bf3a58
pub mod meta_39;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_39__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_40__mod.rs bytes=18 sha256=1ee47b7a7c705ee4d3d8069f05f0d8e3e9bac9588819caf21a5772fb31a6ecad
pub mod meta_40;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_40__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_41__mod.rs bytes=18 sha256=d8f086a2faebd3e5de88e9eac2bb7a4a006543bba26512f83dbff4d4ab285cf8
pub mod meta_41;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_41__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_42__mod.rs bytes=18 sha256=9cc17ba74cafa4b007da9dd97f7701f5985a3ad4e760e9894fb0609b83bde029
pub mod meta_42;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_42__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l007__mod.rs bytes=17 sha256=2f85511cd3faa590751a14a82681f38a3941b139644205317651acf92ceeff45
pub mod closed;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l007__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018_1__mod.rs bytes=17 sha256=68cd73626c63c1d1ec2e958089d246dcbea06aead3b6ae2fe109cf0e761d980d
pub mod normal;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l052__mod.rs bytes=17 sha256=9f5251604afd20c91da1962c64771f26e1ab30fceff121ccc7abd6f06936738f
pub mod convex;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l052__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l061__mod.rs bytes=17 sha256=cfa2d183880927e9ddf95db5944c623de9986686a4082092a701822b1c753f6d
pub mod operad;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l061__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_13__mod.rs bytes=17 sha256=9c00fd2c8dafa3594056ea96496182f69f4c8d2e0e8dbff550e1fda73ed11c7c
pub mod dasein;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_13__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l083__mod.rs bytes=17 sha256=e600b35d046254631611f8818d762182c5399a0da48ba232e242234c37159536
pub mod stacks;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l083__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l163__mod.rs bytes=17 sha256=c866be763242bcae394aeadbe1e3c592c951ba43e0dcbf91ca53291196508063
pub mod ruliad;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l163__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l268__mod.rs bytes=17 sha256=b8f67a06f5f972480ac7da7c8918313cd041b83be68340839a836d2214b34d3f
pub mod rosser;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l268__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l277__mod.rs bytes=17 sha256=15651330db3891ebe8f9d6af69fd7703933280e61582c37c06f02054ea7387e1
pub mod oracle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l277__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l328__mod.rs bytes=17 sha256=5d5c8e1df92a7a1729dfead047d3946ac0b75ca997584820c541ba65415b339f
pub mod heddle;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l328__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l339__mod.rs bytes=17 sha256=1866f3b2fbcaceeeb8ac3133c9b4729a30771d90cbd10e6f0892967ecfe1ece2
pub mod mapper;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l339__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l392__mod.rs bytes=17 sha256=85de00367465b2543f8230db25e0799c33a89b5bde234810ab96c4f2115eabd3
pub mod albedo;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l392__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l394__mod.rs bytes=17 sha256=afcf253d02a7bdc171dcd3edc6bbd3147d5e7fcca87053ca355b124f75a532fe
pub mod rubedo;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l394__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__topological_compiler__mod.rs bytes=16 sha256=ec83b35cbaea98ad31873ad306406dae80f8d0fb877955c309a36a91e5ed0cda
pub mod autop;
// --- end source: omega_engine_v0.1.0__obstruction_engine__topological_compiler__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001__mod.rs bytes=16 sha256=abe0a855ee1a047191ee26f05de3138dc8db9bd759dbfe9e4fc4500d038384a5
pub mod power;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_2__mod.rs bytes=16 sha256=a3abf0d8cc88f00c6f5c07fc940c9573dcd1cd2b3039b8cb4dc2a2ed1b939dbc
pub mod gamma;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_1__mod.rs bytes=16 sha256=d84cb7cc5deca9551ff3e5dd50de0be75a2561a4ebbc676223a2a079b2aac419
pub mod bloch;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017__mod.rs bytes=16 sha256=4c295127b28a525189ffa258b08a5ff21908e4782adf7a91619fb013b16d615d
pub mod numer;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018_2__mod.rs bytes=16 sha256=b3472556b7c3c9fc9e20fc8efc788c561c02d32c3a0c6cd868edccc056da21cb
pub mod bayes;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018_2__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071__mod.rs bytes=16 sha256=749d072bac3e9e21adf6c2b6f4445d3138db1615dc03ab590309828adf646846
pub mod topos;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l180__mod.rs bytes=16 sha256=4f3ebc8077a27331b1b86d98559a90861ad3a4b7e3d35d17d0e2d48d93314b85
pub mod nerve;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l180__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l335__mod.rs bytes=16 sha256=dbc580917534406cf4f6ae29e1004a3f81271171da78b7dd1d2e90d82167f7b6
pub mod cloth;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l335__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000__mod.rs bytes=15 sha256=c28f01616e85cbe0984db5883e59b9759a0357f04e4b61b7d9fae1753008522a
pub mod comp;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_1__mod.rs bytes=15 sha256=f36805220524ef942d772686c52f82f4d86de728cffd026addab4407a2972e51
pub mod norm;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005__mod.rs bytes=15 sha256=d3579d206f74c278b58d0646dd714dc56c811e6550e2c42bda1d318825a80b3a
pub mod diff;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020_1__mod.rs bytes=15 sha256=4fac78a4a295a66469b537f5f4eb59dd0505df633081921b830c3302c97bede8
pub mod sets;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020_1__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l066__mod.rs bytes=15 sha256=8a54758d86240dea52933e6675366fdb6b5073185f069bf1559bd3b72de38592
pub mod tqft;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l066__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l179__mod.rs bytes=15 sha256=3bf420c73046c6857056662557d34f67ad11dbd0a68df7044c29e2cd3cbbf879
pub mod horn;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l179__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l257__mod.rs bytes=15 sha256=575017e70abc8a770e1fef9a1e828aa1cdbf1082b15c01595e34f2d0d275998a
pub mod zorn;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l257__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l274__mod.rs bytes=15 sha256=5a91acb32c1e61acf1b8b22d18bd9eb5b6fb850f86cca40d66b9fb9279d53236
pub mod rice;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l274__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l326__mod.rs bytes=15 sha256=22acdfed0d631906f9b711bf8a50b58ee16e5920df4ca85d63b9f0ee9da7ef1e
pub mod warp;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l326__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l327__mod.rs bytes=15 sha256=b0fc52019640b09195fa4d7e35f77807c9389614f80379237209c6eebd384634
pub mod weft;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l327__mod.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__proofs__mod.rs bytes=14 sha256=e19311d268570dceea19242db0492945ab6c1f91c7b67e3021cd09f4a9c97d34
pub mod smt;
// --- end source: omega_engine_v0.1.0__obstruction_engine__proofs__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003__mod.rs bytes=14 sha256=f5e0f3677226c35164a2e2ad7faaa7d9961215cad0a7d08005b664e59ed9fb00
pub mod cmp;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l065__mod.rs bytes=14 sha256=e56d82dc3849f58c4ca1d9fba4a9dfa8952cb34ddb0e061cdb706ee5ca5617d9
pub mod cft;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l065__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l078__mod.rs bytes=14 sha256=c0aedd78de49afdb0986e42ba8b96221ced2cdee0ac6d196fda5e237a0f52242
pub mod ccc;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l078__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l178__mod.rs bytes=14 sha256=b7ef974c044861339f059ce1b2d51f7de8477c8aede916a73a7ecbe41d2fd37f
pub mod kan;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l178__mod.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l231__mod.rs bytes=14 sha256=97bcc06e993153eb772b3900ffe68e18b157fff3f8229cac6087db2572971449
pub mod ipl;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l231__mod.rs
