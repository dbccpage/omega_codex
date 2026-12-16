// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_7__relational_algebra_foundations.rs bytes=18008 sha256=f658c6d5c1ec32e89aaf052cde9efd938b3a46adbcdefcca5327c9086d2beb88
//! --- yaml
//! title: relational_algebra_foundations
//! lambda: L060_7
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Relational Algebra Topos Foundations
//! substrate: Rust
//! ---
//!
//! # L060_7 — Relational Algebra Foundations
//!
//! Combines Bounty 581 (Data Category D) and Bounty 601 (Codd's Relation as Functor).
//!
//! ## Bounty 581: The Data Category D
//! Objects are attribute sets X ⊆ U (relation schemas). Morphisms are functional
//! dependencies X → Y in F⁺. Composition is Armstrong transitivity; identities
//! by Armstrong reflexivity. The augmentation congruence completes the free category.
//!
//! ## Bounty 601: Codd's Relation as Functor
//! A relation R is a functor from the discrete attribute-index category to the
//! type category T. Tuples are natural transformations from the terminal presheaf
//! to R. The relation is the set of all global sections.
//!
//! ## The Obstruction
//! **Armstrong Completeness Fracture:** The free category on the FD graph misses
//! augmentation. D = Free(G) / ~_aug requires proving the quotient is exactly F⁺.
//!
//! ## Tower bridges
//! ```text
//! down → L060_6 (SQL Closure Theorem)
//! peer → L060_4 (PostGIS Sheaves)
//! peer → L060_5 (Temporal Presheaves)
//! up → L430 (Query-Evaluation Functor)
//! up → L431 (Query Category Equivalence)
//! ```

use std::collections::BTreeSet;

// ============================================================================
// Part I: The Data Category D (Bounty 581)
// ============================================================================

/// A typed attribute in the universal attribute set U.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypedAttribute {
    pub name: String,
    pub data_type: String,
}

/// An attribute set X ⊆ U: an object in the data category D.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AttributeSet {
    pub attributes: BTreeSet<String>,
}

/// A functional dependency X → Y: a morphism in D.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FunctionalDependency {
    pub lhs: BTreeSet<String>,
    pub rhs: BTreeSet<String>,
}

/// The data category D: finitely presented by FD closure.
#[derive(Debug, Clone)]
pub struct DataCategory {
    pub attributes: BTreeSet<String>,
    pub base_fds: Vec<FunctionalDependency>,
    pub closure: Vec<FunctionalDependency>,
}

/// Result of computing the FD closure F⁺.
#[derive(Debug, Clone)]
pub struct ClosureResult {
    pub base_count: usize,
    pub closure_count: usize,
    pub augmentation_needed: usize,
    pub is_complete: bool,
}

/// Armstrong axiom classification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArmstrongAxiom {
    /// Y ⊆ X ⟹ X → Y
    Reflexivity,
    /// X → Y ⟹ XZ → YZ
    Augmentation,
    /// X → Y ∧ Y → Z ⟹ X → Z
    Transitivity,
}

// ============================================================================
// FD Closure: Armstrong's Axioms as Fixpoint
// ============================================================================

/// Compute the attribute closure X⁺ under a set of FDs.
///
/// Morphism: (AttributeSet, Vec<FD>) → AttributeSet
///
/// The closure of X is the maximal Y such that X → Y ∈ F⁺.
/// Computed as a fixpoint: start with X, repeatedly add RHS of
/// any FD whose LHS is contained in the current closure.
pub fn attribute_closure(x: &BTreeSet<String>, fds: &[FunctionalDependency]) -> BTreeSet<String> {
    let max_iterations = fds.len() + 1;
    (0..max_iterations).fold(x.clone(), |acc, _| {
        let new_attrs: BTreeSet<String> = fds
            .iter()
            .filter(|fd| fd.lhs.is_subset(&acc))
            .flat_map(|fd| fd.rhs.iter().cloned())
            .collect();
        acc.union(&new_attrs).cloned().collect()
    })
}

/// Check if X → Y is in F⁺ (derivable from F via Armstrong's axioms).
///
/// X → Y ∈ F⁺ iff Y ⊆ X⁺ (the attribute closure of X under F).
pub fn is_derivable(
    lhs: &BTreeSet<String>,
    rhs: &BTreeSet<String>,
    fds: &[FunctionalDependency],
) -> bool {
    let closure = attribute_closure(lhs, fds);
    rhs.is_subset(&closure)
}

/// Classify which Armstrong axiom derives a given FD.
pub fn classify_derivation(
    fd: &FunctionalDependency,
    base_fds: &[FunctionalDependency],
) -> ArmstrongAxiom {
    match fd.rhs.is_subset(&fd.lhs) {
        true => ArmstrongAxiom::Reflexivity,
        false => {
            let is_augmented = base_fds.iter().any(|base| {
                base.lhs.is_subset(&fd.lhs)
                    && base.rhs.is_subset(&fd.rhs)
                    && fd.lhs.len() > base.lhs.len()
            });
            match is_augmented {
                true => ArmstrongAxiom::Augmentation,
                false => ArmstrongAxiom::Transitivity,
            }
        }
    }
}

/// **Theorem (Data Category Well-Formedness):**
///
/// D is a well-defined category:
/// - Identity: id_X: X → X exists by reflexivity (X ⊆ X).
/// - Composition: X → Y ∧ Y → Z ⟹ X → Z by transitivity.
/// - Associativity: (f ∘ g) ∘ h = f ∘ (g ∘ h) by uniqueness of FD closure.
///
/// Hom_D(X,Y) ≠ ∅ iff X → Y ∈ F⁺.
pub fn build_data_category(
    attributes: &BTreeSet<String>,
    base_fds: &[FunctionalDependency],
) -> DataCategory {
    let subsets: Vec<BTreeSet<String>> = enumerate_small_subsets(attributes, 3);
    let closure: Vec<FunctionalDependency> = subsets
        .iter()
        .flat_map(|x| {
            subsets
                .iter()
                .filter(move |y| is_derivable(x, y, base_fds) && !y.is_empty())
                .map(move |y| FunctionalDependency {
                    lhs: x.clone(),
                    rhs: y.clone(),
                })
        })
        .collect();

    DataCategory {
        attributes: attributes.clone(),
        base_fds: base_fds.to_vec(),
        closure,
    }
}

/// Helper: enumerate subsets of size up to k.
fn enumerate_small_subsets(attrs: &BTreeSet<String>, max_size: usize) -> Vec<BTreeSet<String>> {
    let attrs_vec: Vec<&String> = attrs.iter().collect();
    let n = attrs_vec.len();
    let total = 1u64 << n.min(20);
    (0..total)
        .filter_map(|mask| {
            let subset: BTreeSet<String> = (0..n)
                .filter(|&i| mask & (1u64 << i) != 0)
                .map(|i| attrs_vec[i].clone())
                .collect();
            match subset.len() <= max_size {
                true => Some(subset),
                false => None,
            }
        })
        .collect()
}

/// Verify the Armstrong Completeness Fracture.
pub fn verify_augmentation_fracture(base_fds: &[FunctionalDependency]) -> ClosureResult {
    let all_attrs: BTreeSet<String> = base_fds
        .iter()
        .flat_map(|fd| fd.lhs.iter().chain(fd.rhs.iter()).cloned())
        .collect();

    let transitive_only = base_fds.len();
    let cat = build_data_category(&all_attrs, base_fds);
    let full_closure = cat.closure.len();
    let augmentation_needed = match full_closure > transitive_only {
        true => full_closure - transitive_only,
        false => 0,
    };

    ClosureResult {
        base_count: base_fds.len(),
        closure_count: full_closure,
        augmentation_needed,
        is_complete: augmentation_needed == 0,
    }
}

// ============================================================================
// Part II: Codd's Relation as Functor (Bounty 601)
// ============================================================================

/// A tuple: a natural transformation from the terminal presheaf to R.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Tuple {
    pub values: Vec<(String, String)>,
}

/// A Codd relation: a functor R: AttrIdx → Type.
#[derive(Debug, Clone)]
pub struct CoddRelation {
    pub name: String,
    pub schema: Vec<TypedAttribute>,
    pub tuples: Vec<Tuple>,
}

/// Projection: restriction of the functor to a sub-category.
pub fn project(relation: &CoddRelation, attrs: &BTreeSet<String>) -> CoddRelation {
    let new_schema: Vec<TypedAttribute> = relation
        .schema
        .iter()
        .filter(|a| attrs.contains(&a.name))
        .cloned()
        .collect();

    let new_tuples: Vec<Tuple> = relation
        .tuples
        .iter()
        .map(|t| Tuple {
            values: t
                .values
                .iter()
                .filter(|(name, _)| attrs.contains(name))
                .cloned()
                .collect(),
        })
        .collect();

    let unique_tuples: BTreeSet<Tuple> = new_tuples.into_iter().collect();

    CoddRelation {
        name: format!("π({})", relation.name),
        schema: new_schema,
        tuples: unique_tuples.into_iter().collect(),
    }
}

/// Natural join as pullback in the data category.
pub fn natural_join(r: &CoddRelation, s: &CoddRelation) -> CoddRelation {
    let r_attrs: BTreeSet<String> = r.schema.iter().map(|a| a.name.clone()).collect();
    let s_attrs: BTreeSet<String> = s.schema.iter().map(|a| a.name.clone()).collect();
    let shared: BTreeSet<String> = r_attrs.intersection(&s_attrs).cloned().collect();

    let joined_tuples: Vec<Tuple> = r
        .tuples
        .iter()
        .flat_map(|rt| {
            let r_attrs_for_filter = r_attrs.clone();
            s.tuples
                .iter()
                .filter(|st| {
                    shared.iter().all(|attr| {
                        let rv = rt.values.iter().find(|(n, _)| n == attr).map(|(_, v)| v);
                        let sv = st.values.iter().find(|(n, _)| n == attr).map(|(_, v)| v);
                        rv == sv
                    })
                })
                .map(move |st| {
                    let mut merged = rt.values.clone();
                    st.values
                        .iter()
                        .filter(|(n, _)| !r_attrs_for_filter.contains(n))
                        .cloned()
                        .for_each(|v| merged.push(v));
                    Tuple { values: merged }
                })
        })
        .collect();

    let r_attrs_for_schema = r_attrs.clone();
    let combined_schema: Vec<TypedAttribute> = r
        .schema
        .iter()
        .chain(
            s.schema
                .iter()
                .filter(|a| !r_attrs_for_schema.contains(&a.name)),
        )
        .cloned()
        .collect();

    CoddRelation {
        name: format!("{} ⋈ {}", r.name, s.name),
        schema: combined_schema,
        tuples: joined_tuples,
    }
}

/// **Theorem (Codd Relation is Functor):**
///
/// R: AttrIdx → Type is a functor. Tuples t ∈ R are natural transformations
/// t: 1 → R. Naturality holds trivially since AttrIdx is discrete. □
pub fn verify_codd_functor(relation: &CoddRelation) -> bool {
    let attr_names: BTreeSet<&str> = relation.schema.iter().map(|a| a.name.as_str()).collect();

    relation.tuples.iter().all(|t| {
        let tuple_attrs: BTreeSet<&str> = t.values.iter().map(|(n, _)| n.as_str()).collect();
        tuple_attrs == attr_names
    })
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_fds() -> Vec<FunctionalDependency> {
        vec![
            FunctionalDependency {
                lhs: ["A"].iter().map(|s| s.to_string()).collect(),
                rhs: ["B"].iter().map(|s| s.to_string()).collect(),
            },
            FunctionalDependency {
                lhs: ["B"].iter().map(|s| s.to_string()).collect(),
                rhs: ["C"].iter().map(|s| s.to_string()).collect(),
            },
        ]
    }

    #[test]
    fn test_attribute_closure_transitive() {
        let fds = sample_fds();
        let x: BTreeSet<String> = ["A"].iter().map(|s| s.to_string()).collect();
        let closure = attribute_closure(&x, &fds);
        assert!(closure.contains("A"));
        assert!(closure.contains("B"), "A → B");
        assert!(closure.contains("C"), "A → B, B → C ⟹ A → C (transitivity)");
    }

    #[test]
    fn test_derivability() {
        let fds = sample_fds();
        let a: BTreeSet<String> = ["A"].iter().map(|s| s.to_string()).collect();
        let c: BTreeSet<String> = ["C"].iter().map(|s| s.to_string()).collect();
        assert!(
            is_derivable(&a, &c, &fds),
            "A → C is derivable via transitivity"
        );
    }

    #[test]
    fn test_reflexivity() {
        let fds = sample_fds();
        let ab: BTreeSet<String> = ["A", "B"].iter().map(|s| s.to_string()).collect();
        let a: BTreeSet<String> = ["A"].iter().map(|s| s.to_string()).collect();
        assert!(is_derivable(&ab, &a, &fds), "AB → A by reflexivity");
    }

    #[test]
    fn test_codd_functor_valid() {
        let r = CoddRelation {
            name: "emp".into(),
            schema: vec![
                TypedAttribute {
                    name: "id".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "name".into(),
                    data_type: "str".into(),
                },
            ],
            tuples: vec![
                Tuple {
                    values: vec![("id".into(), "1".into()), ("name".into(), "Alice".into())],
                },
                Tuple {
                    values: vec![("id".into(), "2".into()), ("name".into(), "Bob".into())],
                },
            ],
        };
        assert!(
            verify_codd_functor(&r),
            "Well-formed Codd relation is a valid functor"
        );
    }

    #[test]
    fn test_codd_functor_invalid() {
        let r = CoddRelation {
            name: "bad".into(),
            schema: vec![
                TypedAttribute {
                    name: "id".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "name".into(),
                    data_type: "str".into(),
                },
            ],
            tuples: vec![Tuple {
                values: vec![("id".into(), "1".into())],
            }],
        };
        assert!(
            !verify_codd_functor(&r),
            "Missing attribute → not a valid functor"
        );
    }

    #[test]
    fn test_projection_restricts() {
        let r = CoddRelation {
            name: "emp".into(),
            schema: vec![
                TypedAttribute {
                    name: "id".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "name".into(),
                    data_type: "str".into(),
                },
                TypedAttribute {
                    name: "dept".into(),
                    data_type: "str".into(),
                },
            ],
            tuples: vec![Tuple {
                values: vec![
                    ("id".into(), "1".into()),
                    ("name".into(), "Alice".into()),
                    ("dept".into(), "eng".into()),
                ],
            }],
        };
        let attrs: BTreeSet<String> = ["id", "name"].iter().map(|s| s.to_string()).collect();
        let projected = project(&r, &attrs);
        assert_eq!(projected.schema.len(), 2);
        assert_eq!(projected.tuples[0].values.len(), 2);
    }

    #[test]
    fn test_natural_join_pullback() {
        let r = CoddRelation {
            name: "R".into(),
            schema: vec![
                TypedAttribute {
                    name: "A".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "B".into(),
                    data_type: "int".into(),
                },
            ],
            tuples: vec![
                Tuple {
                    values: vec![("A".into(), "1".into()), ("B".into(), "2".into())],
                },
                Tuple {
                    values: vec![("A".into(), "3".into()), ("B".into(), "4".into())],
                },
            ],
        };
        let s = CoddRelation {
            name: "S".into(),
            schema: vec![
                TypedAttribute {
                    name: "B".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "C".into(),
                    data_type: "int".into(),
                },
            ],
            tuples: vec![
                Tuple {
                    values: vec![("B".into(), "2".into()), ("C".into(), "5".into())],
                },
                Tuple {
                    values: vec![("B".into(), "9".into()), ("C".into(), "6".into())],
                },
            ],
        };
        let joined = natural_join(&r, &s);
        assert_eq!(joined.tuples.len(), 1, "Only B=2 matches");
        assert_eq!(joined.schema.len(), 3, "A, B, C");
    }

    #[test]
    fn test_classify_reflexivity() {
        let fd = FunctionalDependency {
            lhs: ["A", "B"].iter().map(|s| s.to_string()).collect(),
            rhs: ["A"].iter().map(|s| s.to_string()).collect(),
        };
        assert_eq!(
            classify_derivation(&fd, &sample_fds()),
            ArmstrongAxiom::Reflexivity
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_7__relational_algebra_foundations.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__relational_algebra_foundations.rs bytes=13945 sha256=fa6ccfb452a0406f0d5a5f666a30b3f49c9cffb31d4dc119e3a162ddf1e66477

use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypedAttribute {
    pub name: String,
    pub data_type: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AttributeSet {
    pub attributes: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FunctionalDependency {
    pub lhs: BTreeSet<String>,
    pub rhs: BTreeSet<String>,
}

#[derive(Debug, Clone)]
pub struct DataCategory {
    pub attributes: BTreeSet<String>,
    pub base_fds: Vec<FunctionalDependency>,
    pub closure: Vec<FunctionalDependency>,
}

#[derive(Debug, Clone)]
pub struct ClosureResult {
    pub base_count: usize,
    pub closure_count: usize,
    pub augmentation_needed: usize,
    pub is_complete: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArmstrongAxiom {
    Reflexivity,
    Augmentation,
    Transitivity,
}

pub fn attribute_closure(x: &BTreeSet<String>, fds: &[FunctionalDependency]) -> BTreeSet<String> {
    let max_iterations = fds.len() + 1;
    (0..max_iterations).fold(x.clone(), |acc, _| {
        let new_attrs: BTreeSet<String> = fds
            .iter()
            .filter(|fd| fd.lhs.is_subset(&acc))
            .flat_map(|fd| fd.rhs.iter().cloned())
            .collect();
        acc.union(&new_attrs).cloned().collect()
    })
}

pub fn is_derivable(
    lhs: &BTreeSet<String>,
    rhs: &BTreeSet<String>,
    fds: &[FunctionalDependency],
) -> bool {
    let closure = attribute_closure(lhs, fds);
    rhs.is_subset(&closure)
}

pub fn classify_derivation(
    fd: &FunctionalDependency,
    base_fds: &[FunctionalDependency],
) -> ArmstrongAxiom {
    match fd.rhs.is_subset(&fd.lhs) {
        true => ArmstrongAxiom::Reflexivity,
        false => {
            let is_augmented = base_fds.iter().any(|base| {
                base.lhs.is_subset(&fd.lhs)
                    && base.rhs.is_subset(&fd.rhs)
                    && fd.lhs.len() > base.lhs.len()
            });
            match is_augmented {
                true => ArmstrongAxiom::Augmentation,
                false => ArmstrongAxiom::Transitivity,
            }
        }
    }
}

pub fn build_data_category(
    attributes: &BTreeSet<String>,
    base_fds: &[FunctionalDependency],
) -> DataCategory {
    let subsets: Vec<BTreeSet<String>> = enumerate_small_subsets(attributes, 3);
    let closure: Vec<FunctionalDependency> = subsets
        .iter()
        .flat_map(|x| {
            subsets
                .iter()
                .filter(move |y| is_derivable(x, y, base_fds) && !y.is_empty())
                .map(move |y| FunctionalDependency {
                    lhs: x.clone(),
                    rhs: y.clone(),
                })
        })
        .collect();

    DataCategory {
        attributes: attributes.clone(),
        base_fds: base_fds.to_vec(),
        closure,
    }
}

fn enumerate_small_subsets(attrs: &BTreeSet<String>, max_size: usize) -> Vec<BTreeSet<String>> {
    let attrs_vec: Vec<&String> = attrs.iter().collect();
    let n = attrs_vec.len();
    let total = 1u64 << n.min(20);
    (0..total)
        .filter_map(|mask| {
            let subset: BTreeSet<String> = (0..n)
                .filter(|&i| mask & (1u64 << i) != 0)
                .map(|i| attrs_vec[i].clone())
                .collect();
            match subset.len() <= max_size {
                true => Some(subset),
                false => None,
            }
        })
        .collect()
}

pub fn verify_augmentation_fracture(base_fds: &[FunctionalDependency]) -> ClosureResult {
    let all_attrs: BTreeSet<String> = base_fds
        .iter()
        .flat_map(|fd| fd.lhs.iter().chain(fd.rhs.iter()).cloned())
        .collect();

    let transitive_only = base_fds.len();
    let cat = build_data_category(&all_attrs, base_fds);
    let full_closure = cat.closure.len();
    let augmentation_needed = match full_closure > transitive_only {
        true => full_closure - transitive_only,
        false => 0,
    };

    ClosureResult {
        base_count: base_fds.len(),
        closure_count: full_closure,
        augmentation_needed,
        is_complete: augmentation_needed == 0,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Tuple {
    pub values: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub struct CoddRelation {
    pub name: String,
    pub schema: Vec<TypedAttribute>,
    pub tuples: Vec<Tuple>,
}

pub fn project(relation: &CoddRelation, attrs: &BTreeSet<String>) -> CoddRelation {
    let new_schema: Vec<TypedAttribute> = relation
        .schema
        .iter()
        .filter(|a| attrs.contains(&a.name))
        .cloned()
        .collect();

    let new_tuples: Vec<Tuple> = relation
        .tuples
        .iter()
        .map(|t| Tuple {
            values: t
                .values
                .iter()
                .filter(|(name, _)| attrs.contains(name))
                .cloned()
                .collect(),
        })
        .collect();

    let unique_tuples: BTreeSet<Tuple> = new_tuples.into_iter().collect();

    CoddRelation {
        name: format!("π({})", relation.name),
        schema: new_schema,
        tuples: unique_tuples.into_iter().collect(),
    }
}

pub fn natural_join(r: &CoddRelation, s: &CoddRelation) -> CoddRelation {
    let r_attrs: BTreeSet<String> = r.schema.iter().map(|a| a.name.clone()).collect();
    let s_attrs: BTreeSet<String> = s.schema.iter().map(|a| a.name.clone()).collect();
    let shared: BTreeSet<String> = r_attrs.intersection(&s_attrs).cloned().collect();

    let joined_tuples: Vec<Tuple> = r
        .tuples
        .iter()
        .flat_map(|rt| {
            let r_attrs_for_filter = r_attrs.clone();
            s.tuples
                .iter()
                .filter(|st| {
                    shared.iter().all(|attr| {
                        let rv = rt.values.iter().find(|(n, _)| n == attr).map(|(_, v)| v);
                        let sv = st.values.iter().find(|(n, _)| n == attr).map(|(_, v)| v);
                        rv == sv
                    })
                })
                .map(move |st| {
                    let mut merged = rt.values.clone();
                    st.values
                        .iter()
                        .filter(|(n, _)| !r_attrs_for_filter.contains(n))
                        .cloned()
                        .for_each(|v| merged.push(v));
                    Tuple { values: merged }
                })
        })
        .collect();

    let r_attrs_for_schema = r_attrs.clone();
    let combined_schema: Vec<TypedAttribute> = r
        .schema
        .iter()
        .chain(
            s.schema
                .iter()
                .filter(|a| !r_attrs_for_schema.contains(&a.name)),
        )
        .cloned()
        .collect();

    CoddRelation {
        name: format!("{} ⋈ {}", r.name, s.name),
        schema: combined_schema,
        tuples: joined_tuples,
    }
}

pub fn verify_codd_functor(relation: &CoddRelation) -> bool {
    let attr_names: BTreeSet<&str> = relation.schema.iter().map(|a| a.name.as_str()).collect();

    relation.tuples.iter().all(|t| {
        let tuple_attrs: BTreeSet<&str> = t.values.iter().map(|(n, _)| n.as_str()).collect();
        tuple_attrs == attr_names
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_fds() -> Vec<FunctionalDependency> {
        vec![
            FunctionalDependency {
                lhs: ["A"].iter().map(|s| s.to_string()).collect(),
                rhs: ["B"].iter().map(|s| s.to_string()).collect(),
            },
            FunctionalDependency {
                lhs: ["B"].iter().map(|s| s.to_string()).collect(),
                rhs: ["C"].iter().map(|s| s.to_string()).collect(),
            },
        ]
    }

    #[test]
    fn test_attribute_closure_transitive() {
        let fds = sample_fds();
        let x: BTreeSet<String> = ["A"].iter().map(|s| s.to_string()).collect();
        let closure = attribute_closure(&x, &fds);
        assert!(closure.contains("A"));
        assert!(closure.contains("B"), "A → B");
        assert!(closure.contains("C"), "A → B, B → C ⟹ A → C (transitivity)");
    }

    #[test]
    fn test_derivability() {
        let fds = sample_fds();
        let a: BTreeSet<String> = ["A"].iter().map(|s| s.to_string()).collect();
        let c: BTreeSet<String> = ["C"].iter().map(|s| s.to_string()).collect();
        assert!(
            is_derivable(&a, &c, &fds),
            "A → C is derivable via transitivity"
        );
    }

    #[test]
    fn test_reflexivity() {
        let fds = sample_fds();
        let ab: BTreeSet<String> = ["A", "B"].iter().map(|s| s.to_string()).collect();
        let a: BTreeSet<String> = ["A"].iter().map(|s| s.to_string()).collect();
        assert!(is_derivable(&ab, &a, &fds), "AB → A by reflexivity");
    }

    #[test]
    fn test_codd_functor_valid() {
        let r = CoddRelation {
            name: "emp".into(),
            schema: vec![
                TypedAttribute {
                    name: "id".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "name".into(),
                    data_type: "str".into(),
                },
            ],
            tuples: vec![
                Tuple {
                    values: vec![("id".into(), "1".into()), ("name".into(), "Alice".into())],
                },
                Tuple {
                    values: vec![("id".into(), "2".into()), ("name".into(), "Bob".into())],
                },
            ],
        };
        assert!(
            verify_codd_functor(&r),
            "Well-formed Codd relation is a valid functor"
        );
    }

    #[test]
    fn test_codd_functor_invalid() {
        let r = CoddRelation {
            name: "bad".into(),
            schema: vec![
                TypedAttribute {
                    name: "id".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "name".into(),
                    data_type: "str".into(),
                },
            ],
            tuples: vec![Tuple {
                values: vec![("id".into(), "1".into())],
            }],
        };
        assert!(
            !verify_codd_functor(&r),
            "Missing attribute → not a valid functor"
        );
    }

    #[test]
    fn test_projection_restricts() {
        let r = CoddRelation {
            name: "emp".into(),
            schema: vec![
                TypedAttribute {
                    name: "id".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "name".into(),
                    data_type: "str".into(),
                },
                TypedAttribute {
                    name: "dept".into(),
                    data_type: "str".into(),
                },
            ],
            tuples: vec![Tuple {
                values: vec![
                    ("id".into(), "1".into()),
                    ("name".into(), "Alice".into()),
                    ("dept".into(), "eng".into()),
                ],
            }],
        };
        let attrs: BTreeSet<String> = ["id", "name"].iter().map(|s| s.to_string()).collect();
        let projected = project(&r, &attrs);
        assert_eq!(projected.schema.len(), 2);
        assert_eq!(projected.tuples[0].values.len(), 2);
    }

    #[test]
    fn test_natural_join_pullback() {
        let r = CoddRelation {
            name: "R".into(),
            schema: vec![
                TypedAttribute {
                    name: "A".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "B".into(),
                    data_type: "int".into(),
                },
            ],
            tuples: vec![
                Tuple {
                    values: vec![("A".into(), "1".into()), ("B".into(), "2".into())],
                },
                Tuple {
                    values: vec![("A".into(), "3".into()), ("B".into(), "4".into())],
                },
            ],
        };
        let s = CoddRelation {
            name: "S".into(),
            schema: vec![
                TypedAttribute {
                    name: "B".into(),
                    data_type: "int".into(),
                },
                TypedAttribute {
                    name: "C".into(),
                    data_type: "int".into(),
                },
            ],
            tuples: vec![
                Tuple {
                    values: vec![("B".into(), "2".into()), ("C".into(), "5".into())],
                },
                Tuple {
                    values: vec![("B".into(), "9".into()), ("C".into(), "6".into())],
                },
            ],
        };
        let joined = natural_join(&r, &s);
        assert_eq!(joined.tuples.len(), 1, "Only B=2 matches");
        assert_eq!(joined.schema.len(), 3, "A, B, C");
    }

    #[test]
    fn test_classify_reflexivity() {
        let fd = FunctionalDependency {
            lhs: ["A", "B"].iter().map(|s| s.to_string()).collect(),
            rhs: ["A"].iter().map(|s| s.to_string()).collect(),
        };
        assert_eq!(
            classify_derivation(&fd, &sample_fds()),
            ArmstrongAxiom::Reflexivity
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__relational_algebra_foundations.rs
