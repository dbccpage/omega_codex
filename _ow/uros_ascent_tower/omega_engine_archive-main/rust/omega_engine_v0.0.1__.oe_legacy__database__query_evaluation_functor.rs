

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: QueryEvaluationFunctor,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limit_preservation_identical_cardinalities() {
        let v = evaluate_limit_preservation(3, 3);
        assert!(v.sets_equal);
        assert!(v.is_preserved);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn limit_preservation_disjoint_selections() {
        let v = evaluate_limit_preservation(0, 0);
        assert!(v.sets_equal);
        assert!(v.is_preserved);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn limit_preservation_failure_detected() {
        let v = evaluate_limit_preservation(5, 3);
        assert!(!v.sets_equal);
        assert!(!v.is_preserved);
        assert!((v.h1_tear - 2.0).abs() < 1e-12);
    }

    #[test]
    fn limit_idempotence() {
        let v = evaluate_limit_preservation(100, 100);
        assert!(v.is_preserved);
    }

    #[test]
    fn colimit_preservation_identical_cardinalities() {
        let v = evaluate_colimit_preservation(8, 8);
        assert!(v.sets_equal);
        assert!(v.is_preserved);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn colimit_preservation_union_idempotence() {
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

    #[test]
    fn morphism_functoriality_rewrite_preserves_semantics() {
        let v = evaluate_morphism_functoriality(42, 42);
        assert!(v.results_identical);
        assert!(v.is_functorial);
        assert!((v.h1_tear - 0.0).abs() < 1e-12);
    }

    #[test]
    fn morphism_functoriality_non_preserving_detected() {
        let v = evaluate_morphism_functoriality(42, 39);
        assert!(!v.results_identical);
        assert!(!v.is_functorial);
        assert!((v.h1_tear - 3.0).abs() < 1e-12);
    }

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
