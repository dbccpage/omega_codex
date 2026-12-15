
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Tuple {
    pub fields: Vec<(String, f64)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Relation {
    pub name: String,
    pub tuples: Vec<Tuple>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependentFamily {
    pub name: String,
    pub fibers: Vec<Vec<Tuple>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LateralResult {
    pub joined_tuples: Vec<Tuple>,
    pub fiber_cardinalities: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ContextTear {
    NoTear,
    H1Tear { missing_context: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LateralVerdict {
    pub independent_valid: bool,
    pub dependent_valid: bool,
    pub tear: ContextTear,
    pub lateral_result: Option<LateralResult>,
}

fn concat_tuples(left: &Tuple, right: &Tuple) -> Tuple {
    Tuple {
        fields: left
            .fields
            .iter()
            .chain(right.fields.iter())
            .cloned()
            .collect(),
    }
}

pub fn cross_join(left: &Relation, right: &Relation) -> Relation {
    let tuples: Vec<Tuple> = left
        .tuples
        .iter()
        .flat_map(|l| right.tuples.iter().map(move |r| concat_tuples(l, r)))
        .collect();

    Relation {
        name: format!("{}_cross_{}", left.name, right.name),
        tuples,
    }
}

pub fn detect_context_tear(left: &Relation, family: &DependentFamily) -> ContextTear {
    let all_fibers_identical = match family.fibers.first() {
        None => true,
        Some(first) => family.fibers.iter().skip(1).all(|fiber| fiber == first),
    };

    match all_fibers_identical {
        true => ContextTear::NoTear,
        false => ContextTear::H1Tear {
            missing_context: format!(
                "Subquery '{}' varies over rows of '{}': dependent evaluation required",
                family.name, left.name
            ),
        },
    }
}

pub fn lateral_join(left: &Relation, family: &DependentFamily) -> LateralResult {
    let fiber_cardinalities: Vec<usize> = family.fibers.iter().map(|fiber| fiber.len()).collect();

    let joined_tuples: Vec<Tuple> = left
        .tuples
        .iter()
        .zip(family.fibers.iter())
        .flat_map(|(left_row, fiber)| {
            fiber
                .iter()
                .map(move |right_row| concat_tuples(left_row, right_row))
        })
        .collect();

    LateralResult {
        joined_tuples,
        fiber_cardinalities,
    }
}

pub fn lateral_verdict(left: &Relation, family: &DependentFamily) -> LateralVerdict {
    let tear = detect_context_tear(left, family);
    let dependent_result = lateral_join(left, family);

    let independent_valid = matches!(tear, ContextTear::NoTear);

    LateralVerdict {
        independent_valid,
        dependent_valid: true,
        tear,
        lateral_result: Some(dependent_result),
    }
}

pub fn verify_projection(left: &Relation, result: &LateralResult) -> bool {
    let left_field_count = left.tuples.first().map(|t| t.fields.len()).unwrap_or(0);

    result.joined_tuples.iter().all(|joined| {
        let projected: Vec<(String, f64)> = joined
            .fields
            .iter()
            .take(left_field_count)
            .cloned()
            .collect();

        left.tuples.iter().any(|l| l.fields == projected)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_tuple(fields: &[(&str, f64)]) -> Tuple {
        Tuple {
            fields: fields.iter().map(|(k, v)| (k.to_string(), *v)).collect(),
        }
    }

    fn sample_left() -> Relation {
        Relation {
            name: "departments".into(),
            tuples: vec![
                make_tuple(&[("dept_id", 1.0), ("budget", 100.0)]),
                make_tuple(&[("dept_id", 2.0), ("budget", 200.0)]),
            ],
        }
    }

    fn dependent_employees() -> DependentFamily {
        DependentFamily {
            name: "top_employees".into(),
            fibers: vec![
                vec![make_tuple(&[("emp_id", 10.0), ("salary", 50.0)])],
                vec![
                    make_tuple(&[("emp_id", 20.0), ("salary", 80.0)]),
                    make_tuple(&[("emp_id", 21.0), ("salary", 90.0)]),
                ],
            ],
        }
    }

    fn independent_employees() -> DependentFamily {
        let shared = vec![make_tuple(&[("emp_id", 99.0), ("salary", 50.0)])];
        DependentFamily {
            name: "all_employees".into(),
            fibers: vec![shared.clone(), shared],
        }
    }

    #[test]
    fn test_context_tear_detected() {
        let left = sample_left();
        let dep = dependent_employees();
        match detect_context_tear(&left, &dep) {
            ContextTear::H1Tear { .. } => {} // correct
            other => panic!("Expected H1Tear, got {:?}", other),
        }
    }

    #[test]
    fn test_no_tear_for_independent() {
        let left = sample_left();
        let indep = independent_employees();
        assert_eq!(detect_context_tear(&left, &indep), ContextTear::NoTear);
    }

    #[test]
    fn test_lateral_join_produces_correct_count() {
        let left = sample_left();
        let dep = dependent_employees();
        let result = lateral_join(&left, &dep);
        assert_eq!(result.joined_tuples.len(), 3);
        assert_eq!(result.fiber_cardinalities, vec![1, 2]);
    }

    #[test]
    fn test_projection_property() {
        let left = sample_left();
        let dep = dependent_employees();
        let result = lateral_join(&left, &dep);
        assert!(verify_projection(&left, &result));
    }

    #[test]
    fn test_cross_join_cardinality() {
        let left = sample_left();
        let right = Relation {
            name: "roles".into(),
            tuples: vec![
                make_tuple(&[("role_id", 1.0)]),
                make_tuple(&[("role_id", 2.0)]),
                make_tuple(&[("role_id", 3.0)]),
            ],
        };
        let crossed = cross_join(&left, &right);
        assert_eq!(crossed.tuples.len(), 6);
    }

    #[test]
    fn test_verdict_flags_independent_as_invalid() {
        let left = sample_left();
        let dep = dependent_employees();
        let verdict = lateral_verdict(&left, &dep);
        assert!(!verdict.independent_valid);
        assert!(verdict.dependent_valid);
        assert!(verdict.lateral_result.is_some());
    }

    #[test]
    fn test_empty_left_produces_empty_lateral() {
        let empty = Relation {
            name: "empty".into(),
            tuples: vec![],
        };
        let dep = DependentFamily {
            name: "sub".into(),
            fibers: vec![],
        };
        let result = lateral_join(&empty, &dep);
        assert!(result.joined_tuples.is_empty());
    }
}
