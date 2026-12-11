//! Bounded DPO rewriting of one fixed attributed directed-graph schema.
//! AuthorityEffect: None.
//!
//! Explicit injective matches and identity-key monic interface inclusions only;
//! there is no match search and no semantic judge. Refusal codes and their
//! order follow the retired Python module. Digests use its JSON profile
//! (sorted keys, compact separators, raw UTF-8), which is not RFC 8785.

use super::{Outcome, Refusal};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_PARTS: usize = 128;
pub const MAX_LINKS: usize = 256;
pub const MAX_ATTRS: usize = 32;
pub const MAX_ATTRIBUTE_BYTES: usize = 65536;
pub const MAX_FUEL: i64 = 1024;
pub const MAX_RULES: usize = 128;

pub type Attrs = Vec<(String, String)>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    pub id: String,
    pub kind: String,
    pub attrs: Attrs,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    pub id: String,
    pub kind: String,
    pub source: String,
    pub target: String,
    pub attrs: Attrs,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Graph {
    pub parts: Vec<Part>,
    pub links: Vec<Link>,
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub rule_id: String,
    pub left: Graph,
    pub interface: Graph,
    pub right: Graph,
}

fn refuse<T>(code: &'static str) -> Outcome<T> {
    Err(Refusal::new(code, code))
}

pub fn is_identifier(text: &str) -> bool {
    let mut chars = text.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && text.len() <= 96
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))
}

fn identifier(value: &Value) -> Outcome<String> {
    match value.as_str() {
        Some(s) if is_identifier(s) => Ok(s.to_owned()),
        _ => refuse("INVALID_IDENTIFIER"),
    }
}

fn attributes(value: &Value) -> Outcome<Attrs> {
    let Some(items) = value.as_array().filter(|a| a.len() <= MAX_ATTRS) else {
        return refuse("ATTRIBUTE_BOUND");
    };
    let mut keys = BTreeSet::new();
    let mut bytes = 0usize;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let Some([key, text]) = item
            .as_array()
            .map(Vec::as_slice)
            .and_then(|s| <&[Value; 2]>::try_from(s).ok())
        else {
            return refuse("ATTRIBUTE_TYPE");
        };
        let key = identifier(key)?;
        let Some(text) = text.as_str().filter(|_| !keys.contains(&key)) else {
            return refuse("ATTRIBUTE_TYPE_OR_DUPLICATE");
        };
        bytes += key.len() + text.len();
        keys.insert(key.clone());
        out.push((key, text.to_owned()));
    }
    if bytes > MAX_ATTRIBUTE_BYTES {
        return refuse("ATTRIBUTE_BYTE_BOUND");
    }
    out.sort();
    Ok(out)
}

fn field<'a>(element: &'a Value, name: &str) -> &'a Value {
    element.get(name).unwrap_or(&Value::Null)
}

fn decode_part(element: &Value) -> Outcome<Part> {
    Ok(Part {
        id: identifier(field(element, "id"))?,
        kind: identifier(field(element, "kind"))?,
        attrs: attributes(field(element, "attrs"))?,
    })
}

fn decode_link(element: &Value) -> Outcome<Link> {
    Ok(Link {
        id: identifier(field(element, "id"))?,
        kind: identifier(field(element, "kind"))?,
        source: identifier(field(element, "source"))?,
        target: identifier(field(element, "target"))?,
        attrs: attributes(field(element, "attrs"))?,
    })
}

/// Decode and check one graph. A `null` element stands for a Python value
/// that was not a `Part` or `Link`.
pub fn decode_graph(value: &Value) -> Outcome<Graph> {
    let (Some(parts), Some(links)) = (
        field(value, "parts").as_array(),
        field(value, "links").as_array(),
    ) else {
        return refuse("GRAPH_TYPE");
    };
    let mut decoded_parts = Vec::new();
    for p in parts.iter().filter(|p| !p.is_null()) {
        decoded_parts.push(decode_part(p)?);
    }
    let mut decoded_links = Vec::new();
    for l in links.iter().filter(|l| !l.is_null()) {
        decoded_links.push(decode_link(l)?);
    }
    if parts.len() > MAX_PARTS || links.len() > MAX_LINKS {
        return refuse("GRAPH_BOUND");
    }
    if decoded_parts.len() != parts.len() || decoded_links.len() != links.len() {
        return refuse("GRAPH_ELEMENT_TYPE");
    }
    build_graph(decoded_parts, decoded_links)
}

pub fn build_graph(mut parts: Vec<Part>, mut links: Vec<Link>) -> Outcome<Graph> {
    if parts.len() > MAX_PARTS || links.len() > MAX_LINKS {
        return refuse("GRAPH_BOUND");
    }
    let part_ids: BTreeSet<&str> = parts.iter().map(|p| p.id.as_str()).collect();
    let link_ids: BTreeSet<&str> = links.iter().map(|l| l.id.as_str()).collect();
    if part_ids.len() != parts.len() || link_ids.len() != links.len() {
        return refuse("DUPLICATE_ID");
    }
    if links
        .iter()
        .any(|l| !part_ids.contains(l.source.as_str()) || !part_ids.contains(l.target.as_str()))
    {
        return refuse("MISSING_ENDPOINT");
    }
    let bytes: usize = parts
        .iter()
        .flat_map(|p| p.attrs.iter())
        .chain(links.iter().flat_map(|l| l.attrs.iter()))
        .map(|(k, v)| k.len() + v.len())
        .sum();
    if bytes > MAX_ATTRIBUTE_BYTES {
        return refuse("GRAPH_ATTRIBUTE_BYTE_BOUND");
    }
    parts.sort_by(|a, b| a.id.cmp(&b.id));
    links.sort_by(|a, b| a.id.cmp(&b.id));
    Ok(Graph { parts, links })
}

fn attrs_json(attrs: &Attrs) -> Value {
    Value::Array(attrs.iter().map(|(k, v)| json!([k, v])).collect())
}

/// The canonical wire form, which is also what the digest hashes.
pub fn graph_json(graph: &Graph) -> Value {
    let parts: Vec<Value> = graph
        .parts
        .iter()
        .map(|p| json!([p.id, p.kind, attrs_json(&p.attrs)]))
        .collect();
    let links: Vec<Value> = graph
        .links
        .iter()
        .map(|l| json!([l.id, l.kind, l.source, l.target, attrs_json(&l.attrs)]))
        .collect();
    let mut map = Map::new();
    map.insert("links".to_owned(), Value::Array(links));
    map.insert("parts".to_owned(), Value::Array(parts));
    map.insert("schema".to_owned(), json!("pfp.finite-attributed-graph.v1"));
    Value::Object(map)
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

pub fn graph_digest(graph: &Graph) -> String {
    let text = serde_json::to_string(&graph_json(graph)).unwrap_or_default();
    sha256_hex(text.as_bytes())
}

pub fn rule_digest(rule: &Rule) -> String {
    let value = json!([
        rule.rule_id,
        graph_digest(&rule.left),
        graph_digest(&rule.interface),
        graph_digest(&rule.right)
    ]);
    sha256_hex(serde_json::to_string(&value).unwrap_or_default().as_bytes())
}

pub fn decode_rule(value: &Value) -> Outcome<Rule> {
    let rule_id = identifier(field(value, "rule_id"))?;
    let (left, interface, right) = (
        field(value, "left"),
        field(value, "interface"),
        field(value, "right"),
    );
    if left.is_null() || interface.is_null() || right.is_null() {
        return refuse("RULE_GRAPH_TYPE");
    }
    let rule = Rule {
        rule_id,
        left: decode_graph(left)?,
        interface: decode_graph(interface)?,
        right: decode_graph(right)?,
    };
    for side in [&rule.left, &rule.right] {
        let parts: BTreeMap<&str, &Part> = side.parts.iter().map(|p| (p.id.as_str(), p)).collect();
        let links: BTreeMap<&str, &Link> = side.links.iter().map(|l| (l.id.as_str(), l)).collect();
        let monic = rule
            .interface
            .parts
            .iter()
            .all(|p| parts.get(p.id.as_str()) == Some(&p))
            && rule
                .interface
                .links
                .iter()
                .all(|l| links.get(l.id.as_str()) == Some(&l));
        if !monic {
            return refuse("INTERFACE_NOT_MONIC_SUBGRAPH");
        }
    }
    Ok(rule)
}

fn decode_match(value: &Value, required: &BTreeSet<&str>) -> Outcome<BTreeMap<String, String>> {
    let Some(map) = value.as_object() else {
        return refuse("MATCH_DOMAIN");
    };
    let keys: BTreeSet<&str> = map.keys().map(String::as_str).collect();
    if &keys != required {
        return refuse("MATCH_DOMAIN");
    }
    let mut out = BTreeMap::new();
    for (key, target) in map {
        identifier(&json!(key))?;
        out.insert(key.clone(), identifier(target)?);
    }
    let targets: BTreeSet<&String> = out.values().collect();
    if targets.len() != out.len() {
        return refuse("NON_INJECTIVE_MATCH");
    }
    Ok(out)
}

fn decode_protected(value: &Value) -> Outcome<BTreeSet<String>> {
    let Some(items) = value.as_array() else {
        return refuse("PROTECTION_TYPE");
    };
    items.iter().map(identifier).collect()
}

fn fresh(rule_id: &str, local_id: &str, occupied: &mut BTreeSet<String>) -> String {
    let digest = sha256_hex(format!("{rule_id}\0{local_id}").as_bytes());
    let prefix = format!("dpo_{}", &digest[..16]);
    let mut serial = 0usize;
    while occupied.contains(&format!("{prefix}_{serial}")) {
        serial += 1;
    }
    let result = format!("{prefix}_{serial}");
    occupied.insert(result.clone());
    result
}

pub struct Rewrite {
    pub state: Graph,
    pub fuel_remaining: i64,
    pub before_digest: String,
    pub after_digest: String,
    pub rule_id: String,
    pub part_match: BTreeMap<String, String>,
    pub link_match: BTreeMap<String, String>,
}

/// Execute one restricted DPO step on `request`: `state`, `registry`,
/// `rule_id`, `part_match`, `link_match`, `fuel`, `protected_parts`,
/// `protected_links`. `null` marks a value of the wrong Python type.
pub fn apply_registered_rule(request: &Value) -> Outcome<Rewrite> {
    let state = decode_graph(field(request, "state"))?;
    let fuel = field(request, "fuel")
        .as_i64()
        .filter(|f| (1..=MAX_FUEL).contains(f));
    let Some(fuel) = fuel else {
        return refuse("FUEL_BOUND");
    };
    let Some(registry) = field(request, "registry").as_array() else {
        return refuse("REGISTRY_TYPE");
    };
    if registry.iter().any(Value::is_null) {
        return refuse("REGISTRY_TYPE");
    }
    if registry.len() > MAX_RULES {
        return refuse("REGISTRY_BOUND");
    }
    let mut rules: BTreeMap<String, Rule> = BTreeMap::new();
    for entry in registry {
        let rule = decode_rule(entry)?;
        rules.insert(rule.rule_id.clone(), rule);
    }
    if rules.len() != registry.len() {
        return refuse("DUPLICATE_RULE_ID");
    }
    let rule_id = identifier(field(request, "rule_id"))?;
    let Some(rule) = rules.get(&rule_id) else {
        return refuse("UNREGISTERED_RULE");
    };
    let state_parts: BTreeMap<&str, &Part> =
        state.parts.iter().map(|p| (p.id.as_str(), p)).collect();
    let state_links: BTreeMap<&str, &Link> =
        state.links.iter().map(|l| (l.id.as_str(), l)).collect();
    let protected_parts = decode_protected(field(request, "protected_parts"))?;
    if !protected_parts
        .iter()
        .all(|p| state_parts.contains_key(p.as_str()))
    {
        return refuse("MISSING_PROTECTED_ELEMENT");
    }
    let protected_links = decode_protected(field(request, "protected_links"))?;
    if !protected_links
        .iter()
        .all(|l| state_links.contains_key(l.as_str()))
    {
        return refuse("MISSING_PROTECTED_ELEMENT");
    }
    let left_parts: BTreeSet<&str> = rule.left.parts.iter().map(|p| p.id.as_str()).collect();
    let left_links: BTreeSet<&str> = rule.left.links.iter().map(|l| l.id.as_str()).collect();
    let part_match = decode_match(field(request, "part_match"), &left_parts)?;
    let link_match = decode_match(field(request, "link_match"), &left_links)?;
    for part in &rule.left.parts {
        match state_parts.get(part_match[&part.id].as_str()) {
            Some(found) if found.kind == part.kind && found.attrs == part.attrs => {}
            _ => return refuse("PART_MATCH_MISMATCH"),
        }
    }
    for link in &rule.left.links {
        let Some(found) = state_links.get(link_match[&link.id].as_str()) else {
            return refuse("LINK_MATCH_MISMATCH");
        };
        if found.kind != link.kind || found.attrs != link.attrs {
            return refuse("LINK_MATCH_MISMATCH");
        }
        if found.source != part_match[&link.source] || found.target != part_match[&link.target] {
            return refuse("MATCH_NOT_NATURAL");
        }
    }
    let interface_parts: BTreeSet<&str> =
        rule.interface.parts.iter().map(|p| p.id.as_str()).collect();
    let interface_links: BTreeSet<&str> =
        rule.interface.links.iter().map(|l| l.id.as_str()).collect();
    let removed_parts: BTreeSet<String> = rule
        .left
        .parts
        .iter()
        .filter(|p| !interface_parts.contains(p.id.as_str()))
        .map(|p| part_match[&p.id].clone())
        .collect();
    let removed_links: BTreeSet<String> = rule
        .left
        .links
        .iter()
        .filter(|l| !interface_links.contains(l.id.as_str()))
        .map(|l| link_match[&l.id].clone())
        .collect();
    if removed_parts
        .intersection(&protected_parts)
        .next()
        .is_some()
        || removed_links
            .intersection(&protected_links)
            .next()
            .is_some()
    {
        return refuse("PROTECTED_ELEMENT_DELETION");
    }
    let dangling = state.links.iter().any(|l| {
        !removed_links.contains(&l.id)
            && (removed_parts.contains(&l.source) || removed_parts.contains(&l.target))
    });
    if dangling {
        return refuse("DANGLING_CONDITION");
    }
    let mut parts: Vec<Part> = state
        .parts
        .iter()
        .filter(|p| !removed_parts.contains(&p.id))
        .cloned()
        .collect();
    let mut links: Vec<Link> = state
        .links
        .iter()
        .filter(|l| !removed_links.contains(&l.id))
        .cloned()
        .collect();
    let mut occupied_parts: BTreeSet<String> = state_parts.keys().map(|k| k.to_string()).collect();
    let mut occupied_links: BTreeSet<String> = state_links.keys().map(|k| k.to_string()).collect();
    let mut right_parts: BTreeMap<String, String> = interface_parts
        .iter()
        .map(|k| (k.to_string(), part_match[*k].clone()))
        .collect();
    for part in &rule.right.parts {
        if !interface_parts.contains(part.id.as_str()) {
            let id = fresh(&rule_id, &part.id, &mut occupied_parts);
            right_parts.insert(part.id.clone(), id.clone());
            parts.push(Part {
                id,
                kind: part.kind.clone(),
                attrs: part.attrs.clone(),
            });
        }
    }
    for link in &rule.right.links {
        if !interface_links.contains(link.id.as_str()) {
            let id = fresh(&rule_id, &link.id, &mut occupied_links);
            links.push(Link {
                id,
                kind: link.kind.clone(),
                source: right_parts[&link.source].clone(),
                target: right_parts[&link.target].clone(),
                attrs: link.attrs.clone(),
            });
        }
    }
    let result = build_graph(parts, links)?;
    let kept_parts: BTreeMap<&str, &Part> =
        result.parts.iter().map(|p| (p.id.as_str(), p)).collect();
    let kept_links: BTreeMap<&str, &Link> =
        result.links.iter().map(|l| (l.id.as_str(), l)).collect();
    let changed = protected_parts
        .iter()
        .any(|k| kept_parts.get(k.as_str()) != state_parts.get(k.as_str()))
        || protected_links
            .iter()
            .any(|k| kept_links.get(k.as_str()) != state_links.get(k.as_str()));
    if changed {
        return refuse("PROTECTED_ELEMENT_CHANGED");
    }
    Ok(Rewrite {
        before_digest: graph_digest(&state),
        after_digest: graph_digest(&result),
        state: result,
        fuel_remaining: fuel - 1,
        rule_id,
        part_match,
        link_match,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn part(id: &str) -> Value {
        json!({"id": id, "kind": "node", "attrs": []})
    }

    fn graph(parts: &[&str]) -> Value {
        json!({"parts": parts.iter().map(|p| part(p)).collect::<Vec<_>>(), "links": []})
    }

    #[test]
    fn digest_matches_python_profile() {
        let g = decode_graph(&graph(&["b", "a"])).unwrap();
        assert_eq!(g.parts[0].id, "a");
        let text = serde_json::to_string(&graph_json(&g)).unwrap();
        assert_eq!(
            text,
            r#"{"links":[],"parts":[["a","node",[]],["b","node",[]]],"schema":"pfp.finite-attributed-graph.v1"}"#
        );
    }

    #[test]
    fn duplicate_and_bound_refusals() {
        assert_eq!(
            decode_graph(&graph(&["a", "a"])).unwrap_err().code,
            "DUPLICATE_ID"
        );
        assert_eq!(
            decode_graph(&json!({"parts": [{"id": "1x", "kind": "k", "attrs": []}], "links": []}))
                .unwrap_err()
                .code,
            "INVALID_IDENTIFIER"
        );
        assert_eq!(
            decode_graph(&json!({"parts": [null], "links": []}))
                .unwrap_err()
                .code,
            "GRAPH_ELEMENT_TYPE"
        );
    }

    #[test]
    fn insert_rule_adds_a_fresh_part() {
        let root = graph(&["root"]);
        let rule = json!({
            "rule_id": "add_child",
            "left": root, "interface": root,
            "right": {"parts": [part("root"), part("child")], "links": [{"id": "edge", "kind": "e", "source": "child", "target": "root", "attrs": []}]}
        });
        let request = json!({
            "state": graph(&["root"]), "registry": [rule], "rule_id": "add_child",
            "part_match": {"root": "root"}, "link_match": {}, "fuel": 2,
            "protected_parts": ["root"], "protected_links": []
        });
        let rewrite = apply_registered_rule(&request).unwrap();
        assert_eq!(rewrite.state.parts.len(), 2);
        assert_eq!(rewrite.state.links.len(), 1);
        assert_eq!(rewrite.fuel_remaining, 1);
        assert_ne!(rewrite.before_digest, rewrite.after_digest);
    }

    #[test]
    fn fuel_and_registry_refusals() {
        let request = json!({"state": graph(&[]), "registry": [], "rule_id": "r", "part_match": {}, "link_match": {}, "fuel": 0, "protected_parts": [], "protected_links": []});
        assert_eq!(
            apply_registered_rule(&request).err().unwrap().code,
            "FUEL_BOUND"
        );
        let mut unknown = request.clone();
        unknown["fuel"] = json!(1);
        assert_eq!(
            apply_registered_rule(&unknown).err().unwrap().code,
            "UNREGISTERED_RULE"
        );
    }
}
