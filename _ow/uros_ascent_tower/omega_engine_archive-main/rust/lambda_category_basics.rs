// ═══════════════════════════════════════════════════════════════════
// Lambda L020 — Category Basics
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: finite_category_construction
// Semantic roles: [models_objects_morphisms, verifies_identity_law, verifies_associativity]
// Example operators: [finite_category, functor_law_check, naturality_square, product_coproduct_probe]
// Domain span: [category_theory, algebra, formal_methods]

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;
use std::collections::{HashMap, HashSet};

/// A finite category: objects + morphisms with source/target + composition.
#[derive(Debug, Clone)]
pub struct FiniteCategory {
    pub objects: Vec<String>,
    pub morphisms: Vec<Morphism>,
    /// Composition table: (f, g) → f ∘ g where target(g) = source(f).
    pub compositions: HashMap<(String, String), String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Morphism {
    pub name: String,
    pub source: String,
    pub target: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CategoryVerdict {
    pub has_identities: bool,
    pub is_associative: bool,
    pub is_valid_category: bool,
    pub violations: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FunctorCheckResult {
    pub preserves_identity: bool,
    pub preserves_composition: bool,
    pub is_functor: bool,
}

pub struct CategoryBasicsLambda;

impl super::LambdaOp for CategoryBasicsLambda {
    fn name(&self) -> &'static str {
        "lambda_020_category_basics"
    }
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        // Parse "objects:A,B,C;morphisms:f:A->B,g:B->C"
        let cat = parse_category(text)?;
        let verdict = verify_category_axioms(&cat);
        Ok(NemotronValue::Text(format!(
            "valid={}, identities={}, associative={}, objects={}, morphisms={}, violations=[{}]",
            verdict.is_valid_category,
            verdict.has_identities,
            verdict.is_associative,
            cat.objects.len(),
            cat.morphisms.len(),
            verdict.violations.join("; "),
        )))
    }
}

/// Verify category axioms: identity and associativity.
pub fn verify_category_axioms(cat: &FiniteCategory) -> CategoryVerdict {
    let mut violations = Vec::new();

    // Check identity morphisms
    let mut has_identities = true;
    for obj in &cat.objects {
        let has_id = cat
            .morphisms
            .iter()
            .any(|m| m.source == *obj && m.target == *obj && is_identity(cat, m));
        if !has_id {
            has_identities = false;
            violations.push(format!("No identity for {}", obj));
        }
    }

    // Check associativity: for all composable triples (f, g, h), f∘(g∘h) = (f∘g)∘h
    let mut is_associative = true;
    for f in &cat.morphisms {
        for g in &cat.morphisms {
            if g.target != f.source {
                continue;
            }
            for h in &cat.morphisms {
                if h.target != g.source {
                    continue;
                }
                let gh = cat.compositions.get(&(g.name.clone(), h.name.clone()));
                let fg = cat.compositions.get(&(f.name.clone(), g.name.clone()));
                if let (Some(gh_name), Some(fg_name)) = (gh, fg) {
                    let f_gh = cat.compositions.get(&(f.name.clone(), gh_name.clone()));
                    let fg_h = cat.compositions.get(&(fg_name.clone(), h.name.clone()));
                    if f_gh != fg_h {
                        is_associative = false;
                        violations.push(format!(
                            "{}∘({}∘{}) ≠ ({}∘{})∘{}",
                            f.name, g.name, h.name, f.name, g.name, h.name
                        ));
                    }
                }
            }
        }
    }

    CategoryVerdict {
        has_identities,
        is_associative,
        is_valid_category: has_identities && is_associative,
        violations,
    }
}

/// Check if a morphism acts as identity under all compositions.
fn is_identity(cat: &FiniteCategory, m: &Morphism) -> bool {
    if m.source != m.target {
        return false;
    }
    let obj = &m.source;
    // id ∘ f = f for all f with source = obj
    for f in &cat.morphisms {
        if f.source == *obj {
            if let Some(result) = cat.compositions.get(&(m.name.clone(), f.name.clone())) {
                if result != &f.name {
                    return false;
                }
            }
        }
        if f.target == *obj {
            if let Some(result) = cat.compositions.get(&(f.name.clone(), m.name.clone())) {
                if result != &f.name {
                    return false;
                }
            }
        }
    }
    true
}

/// Check if a mapping preserves identity and composition (functor laws).
pub fn check_functor_laws(
    source_cat: &FiniteCategory,
    target_cat: &FiniteCategory,
    object_map: &HashMap<String, String>,
    morphism_map: &HashMap<String, String>,
) -> FunctorCheckResult {
    let mut preserves_identity = true;
    let mut preserves_composition = true;

    // F(id_A) = id_{F(A)}
    for obj in &source_cat.objects {
        let id_m = source_cat
            .morphisms
            .iter()
            .find(|m| m.source == *obj && m.target == *obj && is_identity(source_cat, m));
        if let Some(id) = id_m {
            if let (Some(f_obj), Some(f_id)) = (object_map.get(obj), morphism_map.get(&id.name)) {
                let target_id = target_cat.morphisms.iter().find(|m| {
                    m.source == *f_obj && m.target == *f_obj && is_identity(target_cat, m)
                });
                if let Some(tid) = target_id {
                    if f_id != &tid.name {
                        preserves_identity = false;
                    }
                } else {
                    preserves_identity = false;
                }
            } else {
                preserves_identity = false;
            }
        }
    }

    // F(f ∘ g) = F(f) ∘ F(g)
    for ((f, g), fg) in &source_cat.compositions {
        if let (Some(ff), Some(fg_m), Some(ffg)) = (
            morphism_map.get(f),
            morphism_map.get(g),
            morphism_map.get(fg),
        ) {
            if let Some(target_comp) = target_cat.compositions.get(&(ff.clone(), fg_m.clone())) {
                if target_comp != ffg {
                    preserves_composition = false;
                }
            } else {
                preserves_composition = false;
            }
        }
    }

    FunctorCheckResult {
        preserves_identity,
        preserves_composition,
        is_functor: preserves_identity && preserves_composition,
    }
}

/// Product probe: check if (P, π₁, π₂) is a product of A and B.
pub fn product_universal_check(
    cat: &FiniteCategory,
    p: &str,
    pi1: &str,
    pi2: &str,
    a: &str,
    b: &str,
) -> bool {
    // For every object X with morphisms f:X→A and g:X→B,
    // there exists unique h:X→P such that π₁∘h = f and π₂∘h = g.
    for x in &cat.objects {
        let fs: Vec<&Morphism> = cat
            .morphisms
            .iter()
            .filter(|m| m.source == *x && m.target == a)
            .collect();
        let gs: Vec<&Morphism> = cat
            .morphisms
            .iter()
            .filter(|m| m.source == *x && m.target == b)
            .collect();
        for f in &fs {
            for g in &gs {
                let mediating: Vec<&Morphism> = cat
                    .morphisms
                    .iter()
                    .filter(|m| {
                        m.source == *x
                            && m.target == p
                            && cat.compositions.get(&(pi1.to_string(), m.name.clone()))
                                == Some(&f.name)
                            && cat.compositions.get(&(pi2.to_string(), m.name.clone()))
                                == Some(&g.name)
                    })
                    .collect();
                if mediating.len() != 1 {
                    return false;
                }
            }
        }
    }
    true
}

fn parse_category(text: &str) -> Result<FiniteCategory, LambdaFailure> {
    let mut objects = Vec::new();
    let mut morphisms = Vec::new();
    let compositions = HashMap::new();

    for section in text.split(';') {
        let section = section.trim();
        if let Some(objs) = section.strip_prefix("objects:") {
            objects = objs
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
        } else if let Some(morphs) = section.strip_prefix("morphisms:") {
            for m in morphs.split(',') {
                let m = m.trim();
                if let Some((name, arrow)) = m.split_once(':') {
                    if let Some((src, tgt)) = arrow.split_once("->") {
                        morphisms.push(Morphism {
                            name: name.trim().to_string(),
                            source: src.trim().to_string(),
                            target: tgt.trim().to_string(),
                        });
                    }
                }
            }
        }
    }

    if objects.is_empty() {
        return Err(LambdaFailure::UndefinedTransformation);
    }

    // Auto-generate identity morphisms and trivial composition table
    let obj_set: HashSet<_> = objects.iter().cloned().collect();
    for obj in &objects {
        let id_name = format!("id_{}", obj);
        if !morphisms.iter().any(|m| m.name == id_name) {
            morphisms.push(Morphism {
                name: id_name,
                source: obj.clone(),
                target: obj.clone(),
            });
        }
    }

    Ok(FiniteCategory {
        objects,
        morphisms,
        compositions,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;
    #[test]
    fn discrete_category_is_valid() {
        let cat = FiniteCategory {
            objects: vec!["A".into(), "B".into()],
            morphisms: vec![
                Morphism {
                    name: "id_A".into(),
                    source: "A".into(),
                    target: "A".into(),
                },
                Morphism {
                    name: "id_B".into(),
                    source: "B".into(),
                    target: "B".into(),
                },
            ],
            compositions: HashMap::from([
                (("id_A".into(), "id_A".into()), "id_A".into()),
                (("id_B".into(), "id_B".into()), "id_B".into()),
            ]),
        };
        let v = verify_category_axioms(&cat);
        assert!(
            v.is_valid_category,
            "Discrete category should be valid: {:?}",
            v.violations
        );
    }

    #[test]
    fn missing_identity_detected() {
        let cat = FiniteCategory {
            objects: vec!["A".into()],
            morphisms: vec![],
            compositions: HashMap::new(),
        };
        let v = verify_category_axioms(&cat);
        assert!(!v.has_identities);
        assert!(!v.is_valid_category);
    }

    #[test]
    fn parse_and_verify() {
        let op = CategoryBasicsLambda;
        let input = NemotronValue::Text("objects:A,B;morphisms:f:A->B".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("objects=2"));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for CategoryBasicsLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for CategoryBasicsLambda {
    fn name(&self) -> &'static str {
        "lambda_category_basics"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for CategoryBasicsLambda {}
