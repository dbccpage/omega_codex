//! Register the 25 Wave 2 Canonical Chapter nodes into dag/derivation_dag.json.
//!
//! A one-time registration, kept as a record. The node ids, titles and statements are in
//! `data/wave2_nodes.json` of this crate; code, uuid, Lean module, theorems and oracle are
//! read from each node's paper in dag/derivations/06_wdp. When TFQ-0537 is already in the DAG
//! (it is, in the repository as committed) the binary says so and writes nothing.
//!
//! Difference from the Python script this replaces: that script validated the extended DAG
//! in memory with the DAG validator before writing. The validator is in another crate that
//! this one may not depend on, so this binary refuses to write unless `--write-unvalidated`
//! is given, and then says that the validator has to be run afterwards.
//!
//! The registered nodes list the Rust checks that replaced the two checks the original
//! registration named (`check_primitive_difference`, `check_admission_replay`) under
//! `rust_checks`, and under `rust_module` the kernel port of the Python oracle the paper names
//! (see `codex_check_common::python_port`).

use crate::pyjson::J;
use codex_check_common::repo_path;

pub const DAG_PATH: &str = "dag/derivation_dag.json";
pub const PAPERS_DIR: &str = "dag/derivations/06_wdp";
const NODES_JSON: &str = include_str!("../data/wave2_nodes.json");

/// (id, title, statement) in registration order.
pub fn wave2_rows() -> Vec<(String, String, String)> {
    let rows = J::parse(NODES_JSON).expect("data/wave2_nodes.json parses");
    rows.as_arr()
        .expect("a list")
        .iter()
        .map(|r| {
            let t = |k: &str| r[k].as_str().expect("text field").to_string();
            (t("id"), t("title"), t("statement"))
        })
        .collect()
}

/// The first `key:` followed by optional white space and a non-empty double-quoted text.
pub fn quoted_after(content: &str, key: &str) -> Option<String> {
    let pattern = format!("{key}:");
    for (i, _) in content.match_indices(&pattern) {
        let rest = content[i + pattern.len()..].trim_start();
        if let Some(body) = rest.strip_prefix('"') {
            if let Some(end) = body.find('"') {
                if end > 0 {
                    return Some(body[..end].to_string());
                }
            }
        }
    }
    None
}

/// The quoted items of the first `lean_theorems:` block: the header, white space up to a
/// line end, then one or more lines of the form `- "name"`.
pub fn theorem_list(content: &str) -> Vec<String> {
    for (i, _) in content.match_indices("lean_theorems:") {
        let rest = &content[i + "lean_theorems:".len()..];
        let Some(nl) = rest.find('\n') else { continue };
        if !rest[..nl].trim().is_empty() {
            continue;
        }
        let mut items = Vec::new();
        for line in rest[nl + 1..].split_inclusive('\n') {
            let item = line.trim().strip_prefix('-').map(str::trim_start).and_then(|t| t.strip_prefix('"')).and_then(|t| {
                let end = t.find('"')?;
                (end > 0 && t[end + 1..].trim().is_empty() && line.ends_with('\n')).then(|| t[..end].to_string())
            });
            match item {
                Some(name) => items.push(name),
                None if line.trim().is_empty() && line.ends_with('\n') => continue,
                None => break,
            }
        }
        if !items.is_empty() {
            return items;
        }
    }
    Vec::new()
}

fn paper_for(num: &str) -> Result<(String, String), String> {
    let dir = repo_path(PAPERS_DIR);
    let prefix = format!("tfq_{num}_");
    let mut matching: Vec<String> = std::fs::read_dir(&dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .flatten()
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter(|n| n.starts_with(&prefix) && n.ends_with(".md"))
        .collect();
    matching.sort();
    let name = matching.into_iter().next().ok_or_else(|| format!("Paper for TFQ-{num} not found"))?;
    let content = std::fs::read_to_string(dir.join(&name)).map_err(|e| format!("{name}: {e}"))?.replace("\r\n", "\n");
    Ok((name, content))
}

/// The 25 node objects and the 50 edge objects of the registration.
pub fn build() -> Result<(Vec<J>, Vec<J>), String> {
    let rows = wave2_rows();
    let ids: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    let mut new_nodes = Vec::new();
    for (k, (nid, title, statement)) in rows.iter().enumerate() {
        let num = nid.split('-').nth(1).ok_or("node id without a number")?;
        let (paper_name, content) = paper_for(num)?;
        let get = |key: &str| quoted_after(&content, key).unwrap_or_default();
        let parents: Vec<&str> = if k == 0 { vec!["DER-06"] } else { vec![ids[k - 1]] };
        let children: Vec<&str> = if k + 1 < ids.len() { vec![ids[k + 1]] } else { Vec::new() };
        new_nodes.push(crate::jobj! {
            "id" => nid,
            "code" => get("code"),
            "uuid" => get("uuid"),
            "parents" => parents,
            "children" => children,
            "stage" => "06_wdp",
            "claim_type" => "SOURCE_RECORD",
            "bucket" => "DERIVED",
            "layer" => "6_WDP_CANONICAL_CHAPTER",
            "status_detail" => "LEAN4_AND_RUST_VERIFIED",
            "title" => title,
            "statement" => statement,
            "research_map_refs" => vec!["N14", "RT-07"],
            "unpriced_inputs_or_admissions" => vec!["S0_lean_core_host"],
            "defines_admissions" => Vec::<String>::new(),
            "lean_module" => get("lean_module"),
            "lean_theorems" => theorem_list(&content),
            "rust_module" => codex_check_common::python_port::map_kernel_source(&codex_check_common::repo_root(), &get("python_oracle")).map(J::from).unwrap_or(J::Null),
            "artifacts" => crate::jobj! {
                "lean_file" => J::Null,
                "lean_module" => J::Null,
                "receipt_json" => J::Null,
                "lean_theorems" => Vec::<String>::new(),
                "rust_checks" => vec!["code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs", "code/rust/checks/checks_g07/src/bin/check_admission_replay.rs"],
                "doc_refs" => vec!["dag/derivations/01_pregenesis/foundation_notes/research_map.md".to_string(), format!("dag/derivations/06_wdp/{paper_name}")],
            },
        });
    }
    let mut new_edges = Vec::new();
    for nid in &ids {
        new_edges.push(crate::jobj! {
            "from" => "OWE-01", "to" => *nid, "kind" => "requires_admission",
            "note" => format!("Node {nid} requires explicit admission(s) provided by OWE-01."),
        });
    }
    new_edges.push(crate::jobj! {
        "from" => "DER-06", "to" => ids[0], "kind" => "derives",
        "note" => "Pointed relation apartness extends minimal separation regime.",
    });
    for pair in ids.windows(2) {
        new_edges.push(crate::jobj! {
            "from" => pair[0], "to" => pair[1], "kind" => "derives",
            "note" => format!("Canonical progression derives {} from {}.", pair[1], pair[0]),
        });
    }
    Ok((new_nodes, new_edges))
}

/// Extend a parsed DAG in place; returns false (and changes nothing) when the first node is
/// already there.
pub fn extend(data: &mut J, new_nodes: Vec<J>, new_edges: Vec<J>) -> Result<bool, String> {
    let first = new_nodes.first().and_then(|n| n["id"].as_str()).ok_or("no nodes to register")?.to_string();
    let nodes = data.get_mut("nodes").and_then(|n| n.as_arr_mut()).ok_or("DAG has no nodes list")?;
    if nodes.iter().any(|n| n["id"].as_str() == Some(&first)) {
        return Ok(false);
    }
    nodes.extend(new_nodes);
    let derived = nodes.iter().filter(|n| n["bucket"].as_str() == Some("DERIVED")).count();
    data.get_mut("edges").and_then(|e| e.as_arr_mut()).ok_or("DAG has no edges list")?.extend(new_edges);
    data.get_mut("buckets")
        .and_then(|b| b.get_mut("DERIVED"))
        .filter(|d| d.as_obj().is_some())
        .ok_or("DAG has no DERIVED bucket")?
        .set("count", derived);
    Ok(true)
}

pub fn register(args: &[String]) -> Result<i32, String> {
    let path = repo_path(DAG_PATH);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut data = J::parse(&text).map_err(|e| format!("{DAG_PATH}: {e}"))?;
    let (new_nodes, new_edges) = build()?;
    if !extend(&mut data, new_nodes, new_edges)? {
        println!("TFQ-0537 already in DAG nodes. Skipping append.");
        return Ok(0);
    }
    println!("Total nodes after expansion: {}", data["nodes"].as_arr().map_or(0, |n| n.len()));
    println!("Total edges after expansion: {}", data["edges"].as_arr().map_or(0, |n| n.len()));
    println!("DERIVED bucket count: {}", data["buckets"]["DERIVED"]["count"].as_i64().unwrap_or(0));
    if !args.iter().any(|a| a == "--write-unvalidated") {
        println!("Not written: this binary cannot run the DAG validator. Pass --write-unvalidated to write, then validate.");
        return Ok(1);
    }
    std::fs::write(&path, data.dumps(Some(2), false)).map_err(|e| e.to_string())?;
    println!("Wrote updated DAG to {DAG_PATH} WITHOUT validation; run the DAG validator now.");
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn front_matter_fields_are_read_by_pattern() {
        let content = "uuid: \"\"\nuuid:   \"u-1\"\nlean_theorems:\n  - \"A.b\"\n  - \"A.c\"\npython_oracle: \"x.py\"\n";
        assert_eq!(quoted_after(content, "uuid").as_deref(), Some("u-1"));
        assert_eq!(quoted_after(content, "code"), None);
        assert_eq!(theorem_list(content), ["A.b", "A.c"]);
        assert_eq!(theorem_list("lean_theorems: []\n"), Vec::<String>::new());
    }

    #[test]
    fn registration_matches_the_committed_dag_and_is_idempotent() {
        let (nodes, edges) = build().unwrap();
        assert_eq!((nodes.len(), edges.len()), (25, 25 + 1 + 24));
        let text = std::fs::read_to_string(repo_path(DAG_PATH)).unwrap();
        let mut dag = J::parse(&text).unwrap();
        let before = dag.clone();
        assert!(!extend(&mut dag, nodes.clone(), edges.clone()).unwrap(), "TFQ-0537 is registered already");
        assert_eq!(dag, before);
        // on a DAG without the wave, the nodes and edges are appended and the bucket recounted
        let mut small = crate::jobj! {
            "nodes" => J::Arr(vec![crate::jobj! { "id" => "DER-06", "bucket" => "DERIVED" }]),
            "edges" => J::Arr(Vec::new()),
            "buckets" => crate::jobj! { "DERIVED" => crate::jobj! { "count" => 1 } },
        };
        assert!(extend(&mut small, nodes, edges).unwrap());
        assert_eq!(small["nodes"].as_arr().unwrap().len(), 26);
        assert_eq!(small["edges"].as_arr().unwrap().len(), 50);
        assert_eq!(small["buckets"]["DERIVED"]["count"].as_i64(), Some(26));
        assert_eq!(small["nodes"][1]["parents"], J::arr(["DER-06"]));
        assert_eq!(small["nodes"][25]["children"], J::Arr(Vec::new()));
    }
}
