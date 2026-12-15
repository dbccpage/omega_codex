// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060__lateral_join_dependent_product.rs bytes=13045 sha256=d16bc30fcc56aba8db3ccbb13f113fba6c3c620ebe81472987acf7e8130f0551
//! --- yaml
//! title: lateral_join_dependent_product
//! file_name: lateral_join_dependent_product.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l060/lateral_join_dependent_product.rs
//! status: Diamond
//! invariance_level: Tier 4
//! logic_system: Slice Category — Dependent Product (Π-type)
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Lambda 644 — Lateral Joins (LATERAL / APPLY) as Dependent Products
//!
//! **Operator:** `(Relation, ContextualSubquery) → DependentRelation`
//!
//! In standard relational algebra, a Cartesian Product (CROSS JOIN) forms
//! the categorical product `R × S` in **Rel**. Both factors are evaluated
//! independently. However, SQL `LATERAL` (or T-SQL `CROSS APPLY`) requires
//! the right-hand relation to *reference columns* from the left-hand row.
//!
//! This cannot be represented as an independent categorical product.
//! It is a **dependent product** (Π-type) in the **slice category Rel/R**:
//!
//! ```text
//!   R                    (left relation — the "context")
//!   |
//!   ↓  Γ(r)             (for each row r ∈ R, evaluate S(r))
//!   S(r)                 (right-hand subquery, dependent on r)
//!   |
//!   ↓  Π_{r ∈ R}        (dependent product: fiber over each row)
//!   LATERAL(R, S)        (result: Σ_{r ∈ R} {r} × S(r))
//! ```
//!
//! ## The Obstruction (H¹ Context Tear)
//!
//! Without dependent geometric indexing, a traditional optimizer evaluates
//! the subquery S independently of R. If S references a column from R,
//! this creates an **H¹ context tear**: the right-side function searches
//! for a spatial context that has not yet been bound.
//!
//! The dependent product formally resolves this by evaluating S
//! **point-wise** in the fiber over each row of R.
//!
//! ## Tower bridges
//! ```text
//! down → L060 (Category Theory — slice categories, products)
//!        L041 (Group Theory — structural algebraic foundations)
//! up   → L071 (Topos Theory — subobject classifiers, internal logic)
//!        L082 (Sheaf Theory — section restriction as lateral binding)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// Types — Module Root (Formal Topological Bounds)
// ============================================================================

/// A single tuple (row) in a relation, represented as named fields.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Tuple {
    /// Field names → values (simplified as string keys and f64 values).
    pub fields: Vec<(String, f64)>,
}

/// A relation (object in **Rel**): a finite set of tuples.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Relation {
    pub name: String,
    pub tuples: Vec<Tuple>,
}

/// A contextual subquery: a function `R.row → Relation` evaluated
/// per-row of the left relation. This is the dependent family S(r).
///
/// Represented as a closure-like mapping: for each left tuple,
/// produce a set of right tuples.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependentFamily {
    /// The name of the dependent relation.
    pub name: String,
    /// Pre-computed fibers: for each index i into the left relation,
    /// the list of tuples that S(r_i) produces.
    pub fibers: Vec<Vec<Tuple>>,
}

/// The result of a LATERAL join: Σ_{r ∈ R} {r} × S(r).
/// Each output tuple carries the left context concatenated with
/// the right fiber element.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LateralResult {
    pub joined_tuples: Vec<Tuple>,
    pub fiber_cardinalities: Vec<usize>,
}

/// Diagnostic: what happens when you try an independent cross join
/// on a context-dependent subquery.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ContextTear {
    /// No tear: the subquery is context-free (independent product is valid).
    NoTear,
    /// H¹ context tear: the subquery requires a bound context column.
    H1Tear { missing_context: String },
}

/// Verdict comparing independent vs dependent evaluation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LateralVerdict {
    pub independent_valid: bool,
    pub dependent_valid: bool,
    pub tear: ContextTear,
    pub lateral_result: Option<LateralResult>,
}

// ============================================================================
// Operators — Pure Morphisms
// ============================================================================

/// Concatenate two tuples (left ⊕ right).
///
/// ```text
/// concat_tuples: (&Tuple, &Tuple) → Tuple
/// ```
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

/// Independent Cartesian product: R × S (no context binding).
///
/// ```text
/// cross_join: (&Relation, &Relation) → Relation
/// ```
///
/// This is the categorical product in **Rel**. It works iff S
/// does not reference any column from R.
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

/// Detect whether a dependent family requires context (H¹ tear check).
///
/// ```text
/// detect_context_tear: (&Relation, &DependentFamily) → ContextTear
/// ```
///
/// A context tear exists iff distinct left rows produce distinct
/// fibers — i.e., S is genuinely dependent on r.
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

/// LATERAL JOIN: the dependent product (Π-type) in Rel/R.
///
/// ```text
/// lateral_join: (&Relation, &DependentFamily) → LateralResult
/// ```
///
/// For each row r_i in the left relation R, concatenate r_i with
/// every tuple in the fiber S(r_i). This is the dependent coproduct
/// (sigma-type): Σ_{r ∈ R} {r} × S(r).
///
/// The key categorical insight: this is NOT a product in Rel.
/// It is a product in the **slice category Rel/R**, where the
/// projection π: LATERAL(R,S) → R forgets the right component.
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

/// Full diagnostic: compare independent cross join vs dependent lateral join.
///
/// ```text
/// lateral_verdict: (&Relation, &DependentFamily) → LateralVerdict
/// ```
///
/// If no context tear exists, both strategies yield the same result.
/// If a tear exists, only LATERAL (dependent product) is valid.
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

/// Verify the projection property: π: LATERAL(R,S) → R is a
/// well-defined morphism in the slice category.
///
/// Every output tuple must project back to exactly one left row.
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

// ============================================================================
// Tests
// ============================================================================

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

    /// Context-dependent: each dept gets employees scaled by budget.
    fn dependent_employees() -> DependentFamily {
        DependentFamily {
            name: "top_employees".into(),
            fibers: vec![
                // Dept 1 (budget=100): 1 employee
                vec![make_tuple(&[("emp_id", 10.0), ("salary", 50.0)])],
                // Dept 2 (budget=200): 2 employees
                vec![
                    make_tuple(&[("emp_id", 20.0), ("salary", 80.0)]),
                    make_tuple(&[("emp_id", 21.0), ("salary", 90.0)]),
                ],
            ],
        }
    }

    /// Context-free: same employees for every dept.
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
        // Dept 1: 1 row, Dept 2: 2 rows → total 3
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
        // 2 × 3 = 6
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060__lateral_join_dependent_product.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lateral_join_dependent_product.rs bytes=7137 sha256=bf9af0560cfed5d28d0cb062552cce68fd020951bead8c152e01fe024a9e3b4c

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__lateral_join_dependent_product.rs
