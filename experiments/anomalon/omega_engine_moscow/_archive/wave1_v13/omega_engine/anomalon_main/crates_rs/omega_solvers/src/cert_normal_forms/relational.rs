//! Functional dependencies over named attributes: closure, candidate keys,
//! 1NF to BCNF checks, minimal cover, FD projection, Bernstein 3NF synthesis
//! and the BCNF decomposition tree. AuthorityEffect: None.
//!
//! Dependency lists keep their given order; every set is sorted, so the first
//! violation reported is the first in that order.

use super::pyrepr::{list_repr, set_repr, str_repr, value_repr};
use super::{Outcome, Refusal};
use serde_json::Value;
use std::collections::BTreeSet;

pub type Attrs = BTreeSet<String>;

/// Largest heading the exhaustive key search accepts.
pub const MAX_HEADING: usize = 24;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Fd {
    pub determinant: Attrs,
    pub dependent: Attrs,
}

impl Fd {
    pub fn new(determinant: Attrs, dependent: Attrs) -> Outcome<Self> {
        if determinant.is_empty() {
            return Err(Refusal::new(
                "FD_EMPTY_DETERMINANT",
                "Determinant of functional dependency cannot be empty",
            ));
        }
        if dependent.is_empty() {
            return Err(Refusal::new(
                "FD_EMPTY_DEPENDENT",
                "Dependent of functional dependency cannot be empty",
            ));
        }
        Ok(Self {
            determinant,
            dependent,
        })
    }

    pub fn is_trivial(&self) -> bool {
        self.dependent.is_subset(&self.determinant)
    }

    /// The retired Python `__repr__`: `A,B -> C`.
    pub fn render(&self) -> String {
        let det: Vec<&str> = self.determinant.iter().map(String::as_str).collect();
        let dep: Vec<&str> = self.dependent.iter().map(String::as_str).collect();
        format!("{} -> {}", det.join(","), dep.join(","))
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Schema {
    pub attributes: Attrs,
    pub dependencies: Vec<Fd>,
    /// Declared attribute domains, exactly as supplied (`None` when absent).
    pub domains: Option<Value>,
}

pub type Verdict = (bool, Option<String>);

pub fn closure<'a>(attrs: impl IntoIterator<Item = &'a String>, fds: &[Fd]) -> Attrs {
    let mut out: Attrs = attrs.into_iter().cloned().collect();
    let mut changed = true;
    while changed {
        changed = false;
        for fd in fds {
            if fd.determinant.is_subset(&out) {
                for a in &fd.dependent {
                    changed |= out.insert(a.clone());
                }
            }
        }
    }
    out
}

/// All `size`-element combinations of `items`, in lexicographic index order.
pub fn combinations(items: &[String], size: usize) -> Vec<Attrs> {
    let n = items.len();
    if size == 0 || size > n {
        return Vec::new();
    }
    let mut idx: Vec<usize> = (0..size).collect();
    let mut out = Vec::new();
    loop {
        out.push(idx.iter().map(|&i| items[i].clone()).collect());
        let Some(i) = (0..size).rev().find(|&i| idx[i] != i + n - size) else {
            return out;
        };
        idx[i] += 1;
        for j in i + 1..size {
            idx[j] = idx[j - 1] + 1;
        }
    }
}

impl Schema {
    pub fn closure_of(&self, attrs: &Attrs) -> Attrs {
        closure(attrs, &self.dependencies)
    }

    pub fn is_superkey(&self, attrs: &Attrs) -> bool {
        self.attributes.is_subset(&self.closure_of(attrs))
    }

    pub fn candidate_keys(&self) -> Outcome<Vec<Attrs>> {
        if self.attributes.len() > MAX_HEADING {
            return Err(Refusal::new(
                "RELATIONAL_HEADING_BOUND",
                format!("candidate key search is bounded at {MAX_HEADING} attributes"),
            ));
        }
        let all: Vec<String> = self.attributes.iter().cloned().collect();
        let mut keys: Vec<Attrs> = Vec::new();
        for size in 1..=all.len() {
            for comb in combinations(&all, size) {
                if self.is_superkey(&comb) && !keys.iter().any(|k| k.is_subset(&comb)) {
                    keys.push(comb);
                }
            }
        }
        Ok(keys)
    }

    pub fn prime_attributes(&self) -> Outcome<Attrs> {
        Ok(self.candidate_keys()?.into_iter().flatten().collect())
    }
}

const NON_ATOMIC_TOKENS: &[&str] = &[
    "array",
    "bag",
    "collection",
    "dict",
    "json_array",
    "list",
    "map",
    "multiset",
    "nested",
    "record",
    "relation",
    "relvar",
    "repeating",
    "repeating_group",
    "set",
    "struct",
    "table",
    "tuple",
];

fn has_bracket(text: &str) -> bool {
    text.chars()
        .any(|c| matches!(c, '[' | ']' | '{' | '}' | '<' | '>'))
}

fn is_atomic_domain(domain: &Value) -> bool {
    let Some(text) = domain.as_str() else {
        return false;
    };
    let cleaned = text.trim();
    if cleaned.is_empty() || has_bracket(cleaned) {
        return false;
    }
    let lowered = cleaned.to_lowercase();
    let tokens: Vec<&str> = lowered
        .split(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_'))
        .filter(|t| !t.is_empty())
        .collect();
    !tokens.is_empty() && !tokens.iter().any(|t| NON_ATOMIC_TOKENS.contains(t))
}

pub fn check_1nf(schema: &Schema, domains_override: Option<&Value>) -> Verdict {
    if schema.attributes.is_empty() {
        return (false, Some("Schema has no declared attributes".to_owned()));
    }
    for attr in &schema.attributes {
        if attr.trim().is_empty() {
            return (
                false,
                Some(format!(
                    "1NF Violation: invalid or blank attribute name {}",
                    str_repr(attr)
                )),
            );
        }
        if has_bracket(attr) {
            return (
                false,
                Some(format!(
                    "1NF Non-Atomic Attribute Violation: attribute {} declares nested/collection structure",
                    str_repr(attr)
                )),
            );
        }
    }
    let domains = match domains_override {
        Some(v) if !v.is_null() => Some(v),
        _ => schema.domains.as_ref().filter(|v| !v.is_null()),
    };
    let Some(domains) = domains else {
        return (true, None);
    };
    let Some(map) = domains.as_object() else {
        return (
            false,
            Some("1NF Violation: attribute_domains must be a mapping".to_owned()),
        );
    };
    let missing: Vec<&String> = schema
        .attributes
        .iter()
        .filter(|a| !map.contains_key(a.as_str()))
        .collect();
    if !missing.is_empty() {
        return (
            false,
            Some(format!(
                "1NF Violation: missing domain declaration for attribute(s) {}",
                list_repr(missing)
            )),
        );
    }
    let mut extra: Vec<&String> = map
        .keys()
        .filter(|k| !schema.attributes.contains(k.as_str()))
        .collect();
    extra.sort();
    if !extra.is_empty() {
        return (
            false,
            Some(format!(
                "1NF Violation: domain declared for undeclared attribute(s) {}",
                list_repr(extra)
            )),
        );
    }
    for attr in &schema.attributes {
        let dom = &map[attr.as_str()];
        if !is_atomic_domain(dom) {
            return (
                false,
                Some(format!(
                    "1NF Non-Atomic Domain Violation: attribute {} has non-atomic domain {}",
                    str_repr(attr),
                    value_repr(dom)
                )),
            );
        }
    }
    (true, None)
}

pub fn check_2nf(schema: &Schema) -> Outcome<Verdict> {
    let first = check_1nf(schema, None);
    if !first.0 {
        return Ok(first);
    }
    let keys = schema.candidate_keys()?;
    let primes: Attrs = keys.iter().flatten().cloned().collect();
    let non_primes: Attrs = schema.attributes.difference(&primes).cloned().collect();
    for key in &keys {
        let members: Vec<String> = key.iter().cloned().collect();
        for size in 1..members.len() {
            for subset in combinations(&members, size) {
                let dependent: Attrs = schema
                    .closure_of(&subset)
                    .intersection(&non_primes)
                    .filter(|a| !subset.contains(*a))
                    .cloned()
                    .collect();
                if !dependent.is_empty() {
                    return Ok((
                        false,
                        Some(format!(
                            "2NF Partial Dependency Violation: {} -> {}",
                            set_repr(&subset),
                            set_repr(&dependent)
                        )),
                    ));
                }
            }
        }
    }
    Ok((true, None))
}

pub fn check_3nf(schema: &Schema) -> Outcome<Verdict> {
    let second = check_2nf(schema)?;
    if !second.0 {
        return Ok(second);
    }
    let primes = schema.prime_attributes()?;
    for fd in &schema.dependencies {
        for a in fd.dependent.difference(&fd.determinant) {
            if schema.is_superkey(&fd.determinant) || primes.contains(a) {
                continue;
            }
            return Ok((
                false,
                Some(format!(
                    "3NF Transitive Dependency Violation: {} -> {} (not superkey and attribute not prime)",
                    set_repr(&fd.determinant),
                    a
                )),
            ));
        }
    }
    Ok((true, None))
}

pub fn check_bcnf(schema: &Schema) -> Verdict {
    let first = check_1nf(schema, None);
    if !first.0 {
        return first;
    }
    for fd in &schema.dependencies {
        if !fd.is_trivial() && !schema.is_superkey(&fd.determinant) {
            return (
                false,
                Some(format!(
                    "BCNF Violation: determinant {} is not a candidate superkey",
                    set_repr(&fd.determinant)
                )),
            );
        }
    }
    (true, None)
}

fn singleton(attr: &str) -> Attrs {
    std::iter::once(attr.to_owned()).collect()
}

pub fn minimal_cover(dependencies: &[Fd]) -> Vec<Fd> {
    let mut sorted: Vec<&Fd> = dependencies.iter().collect();
    sorted.sort();
    let mut singles: Vec<Fd> = Vec::new();
    for fd in sorted {
        for attr in &fd.dependent {
            if !fd.determinant.contains(attr) {
                singles.push(Fd {
                    determinant: fd.determinant.clone(),
                    dependent: singleton(attr),
                });
            }
        }
    }
    let simplified: Vec<Fd> = singles
        .iter()
        .map(|fd| {
            let mut det = fd.determinant.clone();
            let target = fd.dependent.iter().next().cloned().unwrap_or_default();
            for attr in fd.determinant.iter() {
                if det.len() > 1 {
                    let mut reduced = det.clone();
                    reduced.remove(attr);
                    if closure(&reduced, &singles).contains(&target) {
                        det = reduced;
                    }
                }
            }
            Fd {
                determinant: det,
                dependent: fd.dependent.clone(),
            }
        })
        .collect();
    let mut current: Vec<Fd> = simplified
        .into_iter()
        .collect::<BTreeSet<Fd>>()
        .into_iter()
        .collect();
    let mut idx = 0;
    while idx < current.len() {
        let others: Vec<Fd> = current
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != idx)
            .map(|(_, f)| f.clone())
            .collect();
        let fd = &current[idx];
        let target = fd.dependent.iter().next().cloned().unwrap_or_default();
        if closure(&fd.determinant, &others).contains(&target) {
            current.remove(idx);
        } else {
            idx += 1;
        }
    }
    current.sort();
    current
}

pub fn project_dependencies(dependencies: &[Fd], subset: &Attrs) -> Vec<Fd> {
    let members: Vec<String> = subset.iter().cloned().collect();
    let mut projected = Vec::new();
    for size in 1..members.len() {
        for det in combinations(&members, size) {
            let dep: Attrs = closure(&det, dependencies)
                .intersection(subset)
                .filter(|a| !det.contains(*a))
                .cloned()
                .collect();
            if !dep.is_empty() {
                projected.push(Fd {
                    determinant: det,
                    dependent: dep,
                });
            }
        }
    }
    minimal_cover(&projected)
}

fn size_then_members(s: &Attrs) -> (usize, Vec<String>) {
    (s.len(), s.iter().cloned().collect())
}

pub fn synthesize_3nf_bernstein(schema: &Schema) -> Outcome<Vec<Attrs>> {
    let cover = minimal_cover(&schema.dependencies);
    let mut groups: Vec<(Attrs, Attrs)> = Vec::new();
    for fd in cover {
        match groups.iter_mut().find(|(det, _)| *det == fd.determinant) {
            Some((_, dep)) => dep.extend(fd.dependent),
            None => groups.push((fd.determinant, fd.dependent)),
        }
    }
    let mut subschemas: Vec<Attrs> = groups
        .into_iter()
        .map(|(det, dep)| det.union(&dep).cloned().collect())
        .collect();
    let keys = schema.candidate_keys()?;
    if !keys.is_empty() {
        let has_key = keys
            .iter()
            .any(|k| subschemas.iter().any(|s| k.is_subset(s)));
        if !has_key {
            let first = keys.iter().min_by_key(|k| size_then_members(k)).cloned();
            subschemas.extend(first);
        }
    }
    let mut pruned: Vec<Attrs> = Vec::new();
    for s1 in &subschemas {
        let strictly_inside = subschemas.iter().any(|s2| s1.is_subset(s2) && s1 != s2);
        if !strictly_inside && !pruned.contains(s1) {
            pruned.push(s1.clone());
        }
    }
    pruned.sort_by_key(size_then_members);
    Ok(pruned)
}

pub fn decompose_bcnf_tree(schema: &Schema) -> Vec<Schema> {
    if check_bcnf(schema).0 {
        return vec![schema.clone()];
    }
    let mut ordered: Vec<&Fd> = schema.dependencies.iter().collect();
    ordered.sort();
    let Some(violating) = ordered
        .into_iter()
        .find(|fd| !fd.is_trivial() && !schema.is_superkey(&fd.determinant))
    else {
        return vec![schema.clone()];
    };
    let x_closure = schema.closure_of(&violating.determinant);
    let r1 = x_closure.clone();
    let removed: Attrs = x_closure
        .difference(&violating.determinant)
        .cloned()
        .collect();
    let r2: Attrs = schema.attributes.difference(&removed).cloned().collect();
    if r1 == schema.attributes || r2 == schema.attributes {
        return vec![schema.clone()];
    }
    let s1 = Schema {
        dependencies: project_dependencies(&schema.dependencies, &r1),
        attributes: r1,
        domains: None,
    };
    let s2 = Schema {
        dependencies: project_dependencies(&schema.dependencies, &r2),
        attributes: r2,
        domains: None,
    };
    let mut out = decompose_bcnf_tree(&s1);
    out.extend(decompose_bcnf_tree(&s2));
    out
}

/// Dependencies implied on each sub-schema, before the preservation test.
fn projected_dependencies(schema: &Schema, sub: &Attrs) -> Vec<Fd> {
    let members: Vec<String> = sub.iter().cloned().collect();
    let mut out = Vec::new();
    for size in 1..members.len() {
        for det in combinations(&members, size) {
            let dep: Attrs = schema
                .closure_of(&det)
                .intersection(sub)
                .filter(|a| !det.contains(*a))
                .cloned()
                .collect();
            if !dep.is_empty() {
                out.push(Fd {
                    determinant: det,
                    dependent: dep,
                });
            }
        }
    }
    out
}

pub fn check_dependency_preservation(schema: &Schema, subs: &[Attrs]) -> Verdict {
    let projected: Vec<Fd> = subs
        .iter()
        .flat_map(|s| projected_dependencies(schema, s))
        .collect();
    for fd in &schema.dependencies {
        if !fd
            .dependent
            .is_subset(&closure(&fd.determinant, &projected))
        {
            return (
                false,
                Some(format!(
                    "Dependency Preservation Violation: original dependency {} is not implied by projections",
                    fd.render()
                )),
            );
        }
    }
    (true, None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn attrs(items: &[&str]) -> Attrs {
        items.iter().map(|s| s.to_string()).collect()
    }

    fn fd(det: &[&str], dep: &[&str]) -> Fd {
        Fd::new(attrs(det), attrs(dep)).unwrap()
    }

    fn schema(heading: &[&str], fds: Vec<Fd>) -> Schema {
        Schema {
            attributes: attrs(heading),
            dependencies: fds,
            domains: None,
        }
    }

    #[test]
    fn combinations_follow_index_order() {
        let items: Vec<String> = ["A", "B", "C"].iter().map(|s| s.to_string()).collect();
        let pairs = combinations(&items, 2);
        assert_eq!(
            pairs,
            vec![attrs(&["A", "B"]), attrs(&["A", "C"]), attrs(&["B", "C"])]
        );
        assert_eq!(combinations(&items, 3).len(), 1);
    }

    #[test]
    fn street_journal_title_is_3nf_not_bcnf() {
        let s = schema(
            &["S", "J", "T"],
            vec![fd(&["S", "J"], &["T"]), fd(&["T"], &["J"])],
        );
        assert_eq!(
            s.candidate_keys().unwrap(),
            vec![attrs(&["J", "S"]), attrs(&["S", "T"])]
        );
        assert!(check_3nf(&s).unwrap().0);
        let (ok, msg) = check_bcnf(&s);
        assert!(!ok);
        assert_eq!(
            msg.unwrap(),
            "BCNF Violation: determinant {'T'} is not a candidate superkey"
        );
    }

    #[test]
    fn order_line_fails_2nf() {
        let s = schema(
            &["OrderId", "LineNo", "OrderDate"],
            vec![
                fd(&["OrderId", "LineNo"], &["OrderDate"]),
                fd(&["OrderId"], &["OrderDate"]),
            ],
        );
        let (ok, msg) = check_2nf(&s).unwrap();
        assert!(!ok);
        assert_eq!(
            msg.unwrap(),
            "2NF Partial Dependency Violation: {'OrderId'} -> {'OrderDate'}"
        );
    }

    #[test]
    fn domains_are_checked() {
        let mut s = schema(&["A", "B"], vec![]);
        s.domains = Some(serde_json::json!({"A": "INTEGER", "B": "LIST<TEXT>"}));
        let (ok, msg) = check_1nf(&s, None);
        assert!(!ok);
        assert!(msg.unwrap().contains("non-atomic domain 'LIST<TEXT>'"));
    }

    #[test]
    fn bernstein_and_bcnf_tree() {
        let s = schema(
            &["A", "B", "C"],
            vec![fd(&["A", "B"], &["C"]), fd(&["C"], &["B"])],
        );
        let tree = decompose_bcnf_tree(&s);
        let heads: Vec<Attrs> = tree.iter().map(|t| t.attributes.clone()).collect();
        assert_eq!(heads, vec![attrs(&["B", "C"]), attrs(&["A", "C"])]);
        let synth = synthesize_3nf_bernstein(&s).unwrap();
        assert_eq!(synth, vec![attrs(&["A", "B", "C"])]);
    }

    #[test]
    fn minimal_cover_drops_redundancy() {
        let cover = minimal_cover(&[fd(&["A"], &["B"]), fd(&["B"], &["C"]), fd(&["A"], &["C"])]);
        assert_eq!(cover, vec![fd(&["A"], &["B"]), fd(&["B"], &["C"])]);
    }
}
