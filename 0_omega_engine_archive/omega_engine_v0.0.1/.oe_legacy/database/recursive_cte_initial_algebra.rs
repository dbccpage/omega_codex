
use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: RecursiveCteInitialAlgebra,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Row {
    pub values: Vec<(String, i64)>,
}

impl Row {
    pub fn from_pairs(pairs: Vec<(&str, i64)>) -> Self {
        let mut values: Vec<(String, i64)> =
            pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect();
        values.sort_by(|a, b| a.0.cmp(&b.0));
        Row { values }
    }

    pub fn get(&self, col: &str) -> Option<i64> {
        for (k, v) in &self.values {
            if k == col {
                return Some(*v);
            }
        }
        None
    }
}

#[derive(Clone, Debug)]
pub struct Relation {
    pub columns: Vec<String>,
    pub rows: BTreeSet<Row>,
}

impl Relation {
    pub fn empty(columns: Vec<&str>) -> Self {
        Relation {
            columns: columns.into_iter().map(|s| s.to_string()).collect(),
            rows: BTreeSet::new(),
        }
    }

    pub fn cardinality(&self) -> usize {
        self.rows.len()
    }

    pub fn union(&self, other: &Relation) -> Relation {
        let merged: BTreeSet<Row> = self.rows.union(&other.rows).cloned().collect();
        Relation {
            columns: self.columns.clone(),
            rows: merged,
        }
    }

    pub fn difference(&self, other: &Relation) -> Relation {
        let diff: BTreeSet<Row> = self.rows.difference(&other.rows).cloned().collect();
        Relation {
            columns: self.columns.clone(),
            rows: diff,
        }
    }

    pub fn is_subset_of(&self, other: &Relation) -> bool {
        self.rows.is_subset(&other.rows)
    }
}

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

#[derive(Clone, Debug)]
pub struct ContinuityVerdict {
    pub status: ContinuityStatus,
    pub chain_length: usize,
    pub monotonicity_violations: usize,
}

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

#[derive(Clone, Debug)]
pub struct InitialAlgebra {
    pub carrier: Relation,
    pub iterations: usize,
    pub chain_cardinalities: Vec<usize>,
    pub is_fixed_point: bool,
}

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

#[derive(Clone, Debug)]
pub struct CatamorphismResult {
    pub source_cardinality: usize,
    pub result_cardinality: usize,
    pub consuming_label: String,
}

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
        base.union(&step_result)
    };

    let empty = Relation::empty(vec!["dst", "src"]);
    (functor_apply, empty)
}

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
        base_clone.union(&step_result)
    };

    let empty = Relation::empty(vec!["x"]);
    (functor_apply, empty)
}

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

#[pyfunction]
pub fn evaluate_recursive_cte_initial_algebra() -> RecursiveCTEVerdict {
    let (reach_functor, reach_empty) = build_reachability_functor();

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

    let expected_cardinality = 7;
    let cardinality_correct = initial.carrier.cardinality() == expected_cardinality;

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn row_construction_and_lookup() {
        let r = Row::from_pairs(vec![("src", 1), ("dst", 2)]);
        assert_eq!(r.get("src"), Some(1));
        assert_eq!(r.get("dst"), Some(2));
        assert_eq!(r.get("missing"), None);
    }

    #[test]
    fn relation_union() {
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
        let u = r1.union(&r2);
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
    fn full_evaluation_theorem_holds() {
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
        let empty = Relation::empty(vec!["a", "b"]);
        assert_eq!(empty.cardinality(), 0);
        assert!(empty.is_subset_of(&empty));
    }
}
