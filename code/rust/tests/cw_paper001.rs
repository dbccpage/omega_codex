//! Independent checks for the paper 001 contextual-prediction node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M02 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir
}

fn hh(prev: u32, payload: u32) -> u32 {
    2 * prev + payload + 1
}

fn envelope_one(initial: u32, eta: u32, k: u32) -> u32 {
    initial + k * eta
}

fn gate(proposer: u32, evaluator: u32, authorizer: u32, prose: bool, root: Option<u32>) -> bool {
    proposer != authorizer
        && evaluator != authorizer
        && proposer != evaluator
        && !prose
        && match root {
            None => false,
            Some(r) => r == 4 && r != proposer && r != evaluator,
        }
}

fn word_has(needle: &str, text: &str) -> bool {
    let bytes = text.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || bytes.len() < n.len() {
        return false;
    }
    let mut i = 0usize;
    while i + n.len() <= bytes.len() {
        if &bytes[i..i + n.len()] == n {
            let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_';
            let after = i + n.len();
            let after_ok = after == bytes.len() || !bytes[after].is_ascii_alphanumeric() && bytes[after] != b'_';
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn id_in_band(id: &str) -> bool {
    if let Some(rest) = id.strip_prefix("DER-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (10500..=10999).contains(&n);
        }
    }
    if let Some(rest) = id.strip_prefix("OWE-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (8000..=8999).contains(&n);
        }
    }
    false
}

#[test]
fn paper001_fixtures_recompute() {
    assert_eq!(hh(0, 5), 6);
    assert_eq!(hh(6, 7), 20);
    assert_eq!(envelope_one(2, 3, 4), 14);
    assert_eq!(envelope_one(2, 3, 5), 17);
    assert!(envelope_one(2, 3, 4) <= 14);
    assert!(envelope_one(2, 3, 5) > 14);
    let same_report = (false, false);
    let other = (false, true);
    assert_eq!(same_report.0, other.0);
    assert_ne!(same_report.1, other.1);
    assert!(gate(1, 2, 3, false, Some(4)));
    assert!(!gate(1, 2, 1, false, Some(4)));
    assert_eq!((5 - 2) * 4, 12);
}

#[test]
fn paper001_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("lean4/CognitiveWarfare/Paper001Contextual.lean");
    let lean_path = root.join(lean_rel);
    let source = fs::read_to_string(&lean_path).expect("lean source");
    for bad in ["sorry", "Classical.choice", "omega", "native_decide", "sorryAx"] {
        assert!(!word_has(bad, &source), "forbidden token {bad}");
    }
    let mut names = Vec::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("theorem ") {
            let name = rest.split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':').next().unwrap();
            names.push(name.to_string());
        }
    }
    assert_eq!(names.len(), 33);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M02-";
    let mut search_from = 0usize;
    while let Some(rel) = dag_text[search_from..].find(marker) {
        let at = search_from + rel;
        let prior = &dag_text[..at];
        let id_key = prior.rfind("\"id\": \"").expect("id before code");
        let id_start = id_key + "\"id\": \"".len();
        let id_end = dag_text[id_start..].find('"').expect("id end") + id_start;
        let id = &dag_text[id_start..id_end];
        assert!(id_in_band(id), "id {id} outside the allowed band");
        found.push(id.to_string());
        search_from = at + marker.len();
    }
    assert_eq!(found.len(), 7, "expected 7 CW-M02 nodes, got {found:?}");

    let tmp = std::env::temp_dir().join("cw_paper001_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.Paper001Contextual\n");
    for name in &names {
        script.push_str(&format!("#print axioms Paper001Contextual.{name}\n"));
    }
    fs::write(&tmp, script).expect("temp lean");
    let output = Command::new("lake")
        .args(["env", "lean", tmp.to_str().expect("tmp path")])
        .current_dir(&root)
        .output()
        .expect("lake env lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "axiom print failed\n{stdout}\n{stderr}");
    for line in stdout.lines() {
        if let Some(rest) = line.split("depends on axioms:").nth(1) {
            let inside = rest.trim().trim_start_matches('[').trim_end_matches(']');
            for axiom in inside.split(',') {
                let axiom = axiom.trim();
                if axiom.is_empty() {
                    continue;
                }
                assert!(axiom == "propext" || axiom == "Quot.sound", "bad axiom {axiom} in {line}");
            }
        } else {
            assert!(line.contains("does not depend on any axioms"), "unexpected axiom line: {line}");
        }
    }
}
