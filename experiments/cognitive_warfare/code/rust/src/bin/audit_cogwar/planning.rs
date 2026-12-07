use super::{catalogue::blank, Result};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

const NODE_STATES: &[&str] = &["existing_component", "defined", "proposed"];
const EDGE_KINDS: &[&str] = &["conditional", "imported", "integration", "derived"];

#[derive(Default)]
struct Dependencies<'a> {
    prerequisites: usize,
    dependents: BTreeSet<&'a str>,
}

fn nonempty(value: &Value) -> Option<&str> {
    value.as_str().filter(|text| !blank(text))
}

fn evidence_path<'a>(node: &str, path: &'a str) -> &'a str {
    // Resolve only known relocations of sealed Paper 005 evidence. Its stored
    // planning DAG continues to record the publication-era paths.
    match (node, path) {
        ("CURATION", "tools/audit_cogwar.py") => "code/rust/src/bin/audit_cogwar/main.rs",
        ("INSTITUTION", "witnessed_decisions/institution_checker.py") => concat!(
            "dag/derivations/publication_records/evidence/",
            "longitudinal-publication-source-20261101/witnessed_decisions/institution_checker.py"
        ),
        ("PEDAGOGY", "aps/README.md") => "dag/derivations/anomalon_pedagogy/aps/README.md",
        _ => path,
    }
}

pub(super) fn validate<'a>(data: &'a Value, root: &Path) -> Result<Vec<&'a str>> {
    if data["format"] != "cogwar-research-dag/1" || data["authority_effect"] != "none" {
        return Err("wrong DAG format or authority effect".into());
    }
    let (Some(nodes), Some(edges)) = (data["nodes"].as_array(), data["edges"].as_array()) else {
        return Err("nonempty nodes and edges list required".into());
    };
    if nodes.is_empty() {
        return Err("nonempty nodes and edges list required".into());
    }

    let root = root.canonicalize()?;
    let mut dependencies = BTreeMap::<&str, Dependencies<'_>>::new();
    for node in nodes {
        let id = nonempty(&node["id"]).ok_or("invalid node")?;
        if dependencies.contains_key(id) {
            return Err("duplicate node".into());
        }
        for field in ["title", "owner", "acceptance", "remaining_obligation"] {
            if nonempty(&node[field]).is_none() {
                return Err(format!("missing node field: {field}").into());
            }
        }
        let state = node["state"]
            .as_str()
            .filter(|state| NODE_STATES.contains(state))
            .ok_or("unregistered state; no implicit completion")?;
        let evidence = node["evidence"]
            .as_array()
            .filter(|paths| state == "proposed" || !paths.is_empty())
            .ok_or("existing/defined node needs evidence")?;
        for item in evidence {
            let path = item.as_str().ok_or("invalid evidence path")?;
            let target = root.join(evidence_path(id, path)).canonicalize();
            if !target.is_ok_and(|resolved| resolved.starts_with(&root) && resolved.is_file()) {
                return Err(format!("evidence path outside root or missing: {path}").into());
            }
        }
        dependencies.insert(id, Dependencies::default());
    }

    for edge in edges {
        if !edge.is_object() {
            return Err("invalid edge".into());
        }
        let (Some(from), Some(to)) = (edge["from"].as_str(), edge["to"].as_str()) else {
            return Err("dangling or reflexive edge".into());
        };
        if from == to || !dependencies.contains_key(to) {
            return Err("dangling or reflexive edge".into());
        }
        let prior = dependencies
            .get_mut(from)
            .ok_or("dangling or reflexive edge")?;
        if !prior.dependents.insert(to) {
            return Err("duplicate edge".into());
        }
        if !edge["kind"]
            .as_str()
            .is_some_and(|kind| EDGE_KINDS.contains(&kind))
        {
            return Err("invalid dependency kind".into());
        }
        if nonempty(&edge["obligation"]).is_none() {
            return Err("dependency needs obligation".into());
        }
        dependencies
            .get_mut(to)
            .expect("validated endpoint")
            .prerequisites += 1;
    }

    let mut ready: Vec<_> = dependencies
        .iter()
        .filter_map(|(&id, node)| (node.prerequisites == 0).then_some(id))
        .collect();
    let mut order = Vec::new();
    while !ready.is_empty() {
        let mut next = Vec::new();
        for id in ready {
            order.push(id);
            let node = dependencies.remove(id).expect("ready node exists");
            for dependent in node.dependents {
                let pending = dependencies
                    .get_mut(dependent)
                    .expect("dependent still pending");
                pending.prerequisites -= 1;
                if pending.prerequisites == 0 {
                    next.push(dependent);
                }
            }
        }
        next.sort_unstable();
        ready = next;
    }
    if !dependencies.is_empty() {
        return Err("dependency cycle".into());
    }
    Ok(order)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{read_json, BUNDLE};
    use serde_json::json;
    use std::path::PathBuf;

    fn fixture() -> (PathBuf, Value) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let dag = read_json(&root.join(BUNDLE).join("dag.json")).unwrap();
        (root, dag)
    }

    #[test]
    fn dag_rejects_cycles_dangling_dependencies_and_duplicates() {
        let (root, dag) = fixture();
        let order = validate(&dag, &root).unwrap();
        assert_eq!(order.len(), 15);
        for (edge, error) in [
            (
                json!({"from":"ENGINE_ADAPTER", "to":"FOUNDATIONS", "kind":"conditional", "obligation":"cycle"}),
                "dependency cycle",
            ),
            (
                json!({"from":"absent", "to":"CASES", "kind":"conditional", "obligation":"missing"}),
                "dangling or reflexive edge",
            ),
            (dag["edges"][0].clone(), "duplicate edge"),
        ] {
            let mut bad = dag.clone();
            bad["edges"].as_array_mut().unwrap().push(edge);
            assert_eq!(validate(&bad, &root).unwrap_err().to_string(), error);
        }
    }

    #[test]
    fn no_implicit_authority_completion_or_evidence_escape() {
        let (root, dag) = fixture();
        let mut bad = dag.clone();
        bad["authority_effect"] = json!("merge");
        assert_eq!(
            validate(&bad, &root).unwrap_err().to_string(),
            "wrong DAG format or authority effect"
        );
        for (field, value, error) in [
            (
                "state",
                json!("complete"),
                "unregistered state; no implicit completion",
            ),
            (
                "evidence",
                json!([]),
                "existing/defined node needs evidence",
            ),
            (
                "evidence",
                json!(["../outside.txt"]),
                "evidence path outside root or missing: ../outside.txt",
            ),
            ("owner", json!(""), "missing node field: owner"),
        ] {
            let mut bad = dag.clone();
            bad["nodes"][0][field] = value;
            assert_eq!(validate(&bad, &root).unwrap_err().to_string(), error);
        }
    }
}
