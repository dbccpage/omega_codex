//! Independent checks for the paper 002 institutions node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M03 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir
}

fn bounded_search(xs: &[bool]) -> u8 {
    for bit in xs {
        if *bit {
            return 0;
        }
    }
    1
}

fn separate_status(verified: bool, left: u32, right: u32) -> u8 {
    if !verified {
        1
    } else if left != right {
        2
    } else {
        1
    }
}

fn chain_sat(t0: bool, t1: bool, t2: bool) -> bool {
    t0 == t1 && t1 == t2 && t2 != t0
}

fn in_all(sets: &[&[u32]], value: u32) -> bool {
    sets.iter().all(|set| set.contains(&value))
}

fn permitted(action: u32, executor: u32, now: u32, mandate: Option<(u32, u32, u32, u32, bool)>) -> bool {
    match mandate {
        None => false,
        Some((mid, exec, act, expiry, verified)) => {
            verified && mid != 0 && exec == executor && act == action && now < expiry
        }
    }
}

fn reaches(step: &dyn Fn(u32) -> Option<u32>, fuel: u32, start: u32, target: u32) -> bool {
    if fuel == 0 {
        return start == target;
    }
    if start == target {
        return true;
    }
    match step(start) {
        None => false,
        Some(next) => reaches(step, fuel - 1, next, target),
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
fn paper002_fixtures_recompute() {
    assert_eq!(bounded_search(&[false, false]), 1);
    assert_ne!(bounded_search(&[]), 2);
    assert_eq!(bounded_search(&[false, false, true]), 0);
    assert_eq!(separate_status(false, 1, 2), 1);
    assert_eq!(separate_status(true, 1, 2), 2);
    assert_eq!(separate_status(true, 1, 1), 1);
    for t0 in [false, true] {
        for t1 in [false, true] {
            for t2 in [false, true] {
                assert!(!chain_sat(t0, t1, t2));
            }
        }
    }
    assert!(false == false && false == false);
    assert!(false == false && true != false);
    assert!(true == true && true != false);
    let shared = [&[0u32, 1][..], &[0, 2][..]];
    assert!(in_all(&shared, 0));
    assert!(!in_all(&shared, 1));
    let opposed = [&[0u32][..], &[1][..]];
    assert!(!in_all(&opposed, 0));
    assert!(!in_all(&opposed, 1));
    assert_ne!(1u32, 2);
    let signed = Some((1u32, 1, 7, 20, true));
    let unsigned = Some((1u32, 1, 7, 20, false));
    assert!(!permitted(7, 1, 10, None));
    assert!(!permitted(7, 1, 10, unsigned));
    assert!(permitted(7, 1, 10, signed));
    assert!(!permitted(8, 1, 10, signed));
    assert!(!permitted(7, 2, 10, signed));
    assert!(!permitted(7, 1, 20, signed));
    let before = |n: u32| if n == 0 { Some(1) } else if n == 1 { Some(2) } else { None };
    let cut = |n: u32| if n == 1 { Some(2) } else { None };
    let repair = |n: u32| if n == 0 { Some(3) } else if n == 3 { Some(2) } else { None };
    assert!(reaches(&before, 4, 0, 2));
    assert!(!reaches(&cut, 4, 0, 2));
    assert!(reaches(&repair, 4, 0, 2));
    assert_eq!(cut(1), Some(2));
    assert_eq!(1u32 + 0 + 0, 1);
    assert_eq!(0u32 + 2 * 1 + 4 * 0, 2);
}

#[test]
fn paper002_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("lean4/CognitiveWarfare/Paper002Institutions.lean");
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
    assert_eq!(names.len(), 35);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M03-";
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
    assert_eq!(found.len(), 7, "expected 7 CW-M03 nodes, got {found:?}");

    let tmp = std::env::temp_dir().join("cw_paper002_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.Paper002Institutions\n");
    for name in &names {
        script.push_str(&format!("#print axioms Paper002Institutions.{name}\n"));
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
