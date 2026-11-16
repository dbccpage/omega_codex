//! Independent checks for the paper 000 finite-memory node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M01 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir
}

fn spent_unit(k: u32) -> u32 {
    let mut total = 0u32;
    let mut i = 0u32;
    while i < k {
        total += 1;
        i += 1;
    }
    total
}

fn sum_pow_two(n: u32) -> u32 {
    let mut total = 0u32;
    let mut term = 1u32;
    let mut i = 0u32;
    while i < n {
        total += term;
        term *= 2;
        i += 1;
    }
    total
}

fn class_count(labels: &[u32; 4], act: &[u32; 4]) -> usize {
    let mut seen: Vec<u32> = Vec::new();
    let mut i = 0usize;
    while i < 4 {
        let key = labels[i] * 4 + labels[act[i] as usize];
        if !seen.contains(&key) {
            seen.push(key);
        }
        i += 1;
    }
    seen.len()
}

fn bits(classes: u32) -> u32 {
    (classes - 1).ilog2() + 1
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
fn paper000_fixtures_recompute() {
    assert_eq!(spent_unit(0), 0);
    assert_eq!(spent_unit(7), 7);
    assert_eq!(sum_pow_two(7), 127);
    assert_eq!(16 * 256 * 16, 65536);
    let labels = [0, 0, 1, 1];
    assert_eq!(class_count(&labels, &[0, 1, 2, 3]), 2);
    assert_eq!(class_count(&labels, &[0, 2, 1, 3]), 4);
    assert_eq!(bits(2), 1);
    assert_eq!(bits(4), 2);
    let swapped_left = (false, false);
    let swapped_right = (true, false);
    assert_eq!(swapped_left.0, (false, true).0);
    assert_ne!(swapped_left.0, swapped_right.0);
    let blocked = (false, false);
    assert_eq!(blocked, (false, false));
}

#[test]
fn paper000_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("lean4/CognitiveWarfare/Paper000Relational.lean");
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
    assert_eq!(names.len(), 55);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M01-";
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
    assert_eq!(found.len(), 12, "expected 12 CW-M01 nodes, got {found:?}");

    let tmp = std::env::temp_dir().join("cw_paper000_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.Paper000Relational\n");
    for name in &names {
        script.push_str(&format!("#print axioms Paper000Relational.{name}\n"));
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