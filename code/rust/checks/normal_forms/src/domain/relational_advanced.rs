//! Advanced relational normal forms and decompositions.
//!
//! Ports `normal_forms/domain/relational_advanced.py`: EKNF, GYO reduction,
//! Bernstein 3NF synthesis, FD projection, the Tsou-Fischer BCNF tree,
//! partitioned normal form nest and unnest, and the temporal 6NF helpers.
//! Rows for the nest, unnest and interval join are JSON objects.

use std::collections::BTreeSet;

use serde_json::{Map, Value};

use super::error::{DomainError, DomainResult};
use super::pyfmt;
use super::relational::{
    check_bcnf, combinations, compute_attribute_closure, compute_minimal_cover, AttrSet, FunctionalDependency,
    RelationalSchema, Verdict,
};

/// EKNF (Zaniolo 1982): every non-trivial X -> A has X a superkey or A an elementary key attribute.
pub fn check_eknf(schema: &RelationalSchema) -> Verdict {
    let keys = schema.candidate_keys();
    if keys.is_empty() {
        return (false, Some("No candidate keys found".to_string()));
    }
    let mut elementary = AttrSet::new();
    for key in &keys {
        if is_elementary_key(schema, key) {
            elementary.extend(key.iter().cloned());
        }
    }
    for fd in &schema.dependencies {
        if let Some(v) = eknf_violation(schema, fd, &elementary) {
            return (false, Some(v));
        }
    }
    (true, None)
}

fn eknf_violation(schema: &RelationalSchema, fd: &FunctionalDependency, elementary: &AttrSet) -> Option<String> {
    if fd.is_trivial() || schema.is_superkey(&fd.determinant) {
        return None;
    }
    let attribute = fd.dependent.difference(&fd.determinant).find(|a| !elementary.contains(*a))?;
    Some(format!(
        "EKNF Violation: {} -> {attribute} (determinant is not a superkey and attribute '{attribute}' is not an elementary key attribute)",
        pyfmt::set_repr(&fd.determinant)
    ))
}

fn is_elementary_key(schema: &RelationalSchema, key: &AttrSet) -> bool {
    let others: AttrSet = schema.attributes.difference(key).cloned().collect();
    if others.is_empty() {
        return true;
    }
    others.iter().any(|attribute| {
        !key.iter().any(|member| {
            let mut reduced = key.clone();
            reduced.remove(member);
            schema.attribute_closure(&reduced).contains(attribute)
        })
    })
}

/// GYO reduction for hypergraph alpha-acyclicity: `(is_acyclic, remaining_schemes, step_trace)`.
pub fn gyo_reduction(schemes: &[AttrSet]) -> (bool, Vec<AttrSet>, Vec<String>) {
    let mut current: Vec<AttrSet> = schemes.iter().filter(|e| !e.is_empty()).cloned().collect();
    let mut steps = Vec::new();
    let mut changed = true;
    while changed && current.len() > 1 {
        changed = eliminate_subset(&mut current, &mut steps) || eliminate_ear(&mut current, &mut steps);
    }
    let acyclic = current.len() <= 1;
    (acyclic, if acyclic { Vec::new() } else { current }, steps)
}

fn sorted_list(set: &AttrSet) -> String {
    pyfmt::list_repr_str(&set.iter().cloned().collect::<Vec<_>>())
}

fn eliminate_subset(sets: &mut Vec<AttrSet>, steps: &mut Vec<String>) -> bool {
    for i in 0..sets.len() {
        for j in 0..sets.len() {
            if i != j && sets[i].is_subset(&sets[j]) {
                let removed = sets.remove(i);
                let superset = if j > i { &sets[j - 1] } else { &sets[j] };
                steps.push(format!("eliminate_subset {} <= {}", sorted_list(&removed), sorted_list(superset)));
                return true;
            }
        }
    }
    false
}

fn eliminate_ear(sets: &mut Vec<AttrSet>, steps: &mut Vec<String>) -> bool {
    for index in 0..sets.len() {
        let others: Vec<&AttrSet> = sets.iter().enumerate().filter(|(i, _)| *i != index).map(|(_, s)| s).collect();
        let shared: AttrSet =
            sets[index].iter().filter(|v| others.iter().any(|o| o.contains(*v))).cloned().collect();
        if others.iter().any(|c| shared.is_subset(c)) {
            let removed = sets.remove(index);
            steps.push(format!("eliminate_ear {} (shared {})", sorted_list(&removed), sorted_list(&shared)));
            return true;
        }
    }
    false
}

/// Bernstein (1976) 3NF synthesis: dependency preserving and lossless.
pub fn synthesize_3nf_bernstein(schema: &RelationalSchema) -> Vec<AttrSet> {
    let cover = compute_minimal_cover(&schema.dependency_list());
    let mut groups: Vec<(AttrSet, AttrSet)> = Vec::new();
    for fd in &cover {
        if let Some(entry) = groups.iter_mut().find(|(d, _)| *d == fd.determinant) {
            entry.1.extend(fd.dependent.iter().cloned());
        } else {
            groups.push((fd.determinant.clone(), fd.dependent.clone()));
        }
    }
    let mut subschemas: Vec<AttrSet> = groups.iter().map(|(d, y)| d.union(y).cloned().collect()).collect();
    let keys = schema.candidate_keys();
    if !keys.is_empty() {
        let has_key = keys.iter().any(|k| subschemas.iter().any(|s| k.is_subset(s)));
        if !has_key {
            let mut ordered = keys.clone();
            ordered.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
            subschemas.push(ordered[0].clone());
        }
    }
    let mut pruned: Vec<AttrSet> = Vec::new();
    for s1 in &subschemas {
        let dominated = subschemas.iter().any(|s2| s1.is_subset(s2) && s1 != s2);
        if !dominated && !pruned.contains(s1) {
            pruned.push(s1.clone());
        }
    }
    pruned.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
    pruned
}

/// The exact projection of the dependencies onto an attribute subset, as a minimal cover.
pub fn project_functional_dependencies(dependencies: &[FunctionalDependency], subset: &AttrSet) -> Vec<FunctionalDependency> {
    let members: Vec<String> = subset.iter().cloned().collect();
    let mut projected = Vec::new();
    for r in 1..members.len() {
        for comb in combinations(&members, r) {
            let det: AttrSet = comb.into_iter().collect();
            let dep: AttrSet = compute_attribute_closure(&det, dependencies)
                .intersection(subset)
                .filter(|a| !det.contains(*a))
                .cloned()
                .collect();
            if !dep.is_empty() {
                projected.push(FunctionalDependency { determinant: det, dependent: dep });
            }
        }
    }
    compute_minimal_cover(&projected)
}

/// Tsou and Fischer (1982) BCNF decomposition tree with lexicographic tie-breaking.
pub fn decompose_bcnf_tree(schema: &RelationalSchema) -> Vec<RelationalSchema> {
    if check_bcnf(schema).0 {
        return vec![schema.clone()];
    }
    let violating = schema.dependencies.iter().find(|fd| !fd.is_trivial() && !schema.is_superkey(&fd.determinant));
    let violating = match violating {
        Some(v) => v.clone(),
        None => return vec![schema.clone()],
    };
    let closure = schema.attribute_closure(&violating.determinant);
    let r1 = closure.clone();
    let lost: AttrSet = closure.difference(&violating.determinant).cloned().collect();
    let r2: AttrSet = schema.attributes.difference(&lost).cloned().collect();
    if r1 == schema.attributes || r2 == schema.attributes {
        return vec![schema.clone()];
    }
    let deps = schema.dependency_list();
    let s1 = RelationalSchema::new(r1.clone(), project_functional_dependencies(&deps, &r1).into_iter().collect());
    let s2 = RelationalSchema::new(r2.clone(), project_functional_dependencies(&deps, &r2).into_iter().collect());
    let mut out = decompose_bcnf_tree(&s1);
    out.extend(decompose_bcnf_tree(&s2));
    out
}

fn field<'a>(row: &'a Map<String, Value>, key: &str) -> DomainResult<&'a Value> {
    row.get(key).ok_or_else(|| DomainError::key(pyfmt::repr_str(key)))
}

/// Partitioned normal form nest (Roth, Korth and Silberschatz 1988).
pub fn pnf_nest(
    relation: &[Map<String, Value>],
    group_keys: &[String],
    nested_key: &str,
    sub_attrs: &[String],
) -> DomainResult<Vec<Map<String, Value>>> {
    let mut grouped: Vec<(Vec<Value>, Vec<Value>)> = Vec::new();
    for row in relation {
        let key: Vec<Value> = group_keys.iter().map(|k| field(row, k).cloned()).collect::<DomainResult<_>>()?;
        let mut child = Map::new();
        for a in sub_attrs {
            child.insert(a.clone(), field(row, a)?.clone());
        }
        match grouped.iter_mut().find(|(k, _)| *k == key) {
            Some(entry) => entry.1.push(Value::Object(child)),
            None => grouped.push((key, vec![Value::Object(child)])),
        }
    }
    Ok(grouped
        .into_iter()
        .map(|(key, children)| {
            let mut entry: Map<String, Value> = group_keys.iter().cloned().zip(key).collect();
            entry.insert(nested_key.to_string(), Value::Array(children));
            entry
        })
        .collect())
}

/// Partitioned normal form unnest: rebuild the flat relation.
pub fn pnf_unnest(nested_relation: &[Map<String, Value>], nested_key: &str) -> DomainResult<Vec<Map<String, Value>>> {
    let mut flat = Vec::new();
    for row in nested_relation {
        let parent: Map<String, Value> =
            row.iter().filter(|(k, _)| k.as_str() != nested_key).map(|(k, v)| (k.clone(), v.clone())).collect();
        let children = match row.get(nested_key) {
            None => continue,
            Some(Value::Array(items)) => items,
            Some(_) => return Err(DomainError::type_error("nested children must be a list of mappings")),
        };
        for child in children {
            let child = child
                .as_object()
                .ok_or_else(|| DomainError::type_error("'child' object is not a mapping"))?;
            let mut merged = parent.clone();
            for (k, v) in child {
                merged.insert(k.clone(), v.clone());
            }
            flat.push(merged);
        }
    }
    Ok(flat)
}

/// Split into irreducible 6NF relvars: one per non-prime attribute, keyed by the first candidate key.
pub fn temporal_6nf_decompose(schema: &RelationalSchema, _temporal_key_attrs: &[String]) -> Vec<RelationalSchema> {
    let keys = schema.candidate_keys();
    let Some(primary) = keys.first() else {
        return vec![schema.clone()];
    };
    let primes = schema.prime_attributes();
    let non_prime: Vec<&String> = schema.attributes.difference(&primes).collect();
    if non_prime.len() <= 1 {
        return vec![schema.clone()];
    }
    let deps = schema.dependency_list();
    non_prime
        .into_iter()
        .map(|np| {
            let mut attrs = primary.clone();
            attrs.insert(np.clone());
            let fds: BTreeSet<FunctionalDependency> = project_functional_dependencies(&deps, &attrs).into_iter().collect();
            RelationalSchema::new(attrs, fds)
        })
        .collect()
}

/// Interval join of two 6NF temporal relations on the key attributes and the time attribute.
pub fn temporal_interval_join(
    r1: &[Map<String, Value>],
    r2: &[Map<String, Value>],
    key_attrs: &[String],
    time_attr: &str,
) -> DomainResult<Vec<Map<String, Value>>> {
    let mut joined = Vec::new();
    for a in r1 {
        for b in r2 {
            let mut keys_match = true;
            for k in key_attrs {
                if field(a, k)? != field(b, k)? {
                    keys_match = false;
                    break;
                }
            }
            if keys_match && field(a, time_attr)? == field(b, time_attr)? {
                let mut merged = a.clone();
                for (k, v) in b {
                    merged.insert(k.clone(), v.clone());
                }
                joined.push(merged);
            }
        }
    }
    Ok(joined)
}
