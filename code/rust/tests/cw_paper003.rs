//! Independent checks for the paper 003 Bell node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M04 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir
}

fn bxor(a: bool, b: bool) -> bool {
    if !a {
        b
    } else if !b {
        true
    } else {
        false
    }
}

fn xor3(a: bool, b: bool, c: bool) -> bool {
    bxor(bxor(a, b), c)
}

fn quad_xor(x1: bool, y1: bool, x2: bool, y2: bool, x3: bool, y3: bool) -> bool {
    bxor(
        bxor(
            bxor(xor3(x1, y2, y3), xor3(y1, x2, y3)),
            xor3(y1, y2, x3),
        ),
        xor3(x1, x2, x3),
    )
}

fn hit(actual: bool, want: bool) -> u32 {
    if actual == want { 1 } else { 0 }
}

fn ghz_hits(x1: bool, y1: bool, x2: bool, y2: bool, x3: bool, y3: bool) -> u32 {
    hit(xor3(x1, y2, y3), false)
        + hit(xor3(y1, x2, y3), false)
        + hit(xor3(y1, y2, x3), false)
        + hit(xor3(x1, x2, x3), true)
}

fn d(a: bool, b: bool) -> u32 {
    if a == b { 0 } else { 1 }
}

fn cleared(k: u32) -> u32 {
    (3 * k - 4) * (k + 1) + 3
}

fn poly_num(k: u32) -> u32 {
    3 * k * k - k - 1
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
fn paper003_fixtures_recompute() {
    let bits = [false, true];
    for &x1 in &bits {
        for &y1 in &bits {
            for &x2 in &bits {
                for &y2 in &bits {
                    for &x3 in &bits {
                        for &y3 in &bits {
                            assert!(!quad_xor(x1, y1, x2, y2, x3, y3));
                            assert!(ghz_hits(x1, y1, x2, y2, x3, y3) <= 3);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(ghz_hits(false, false, false, false, false, false), 3);
    assert!(!xor3(false, false, false));
    for &t0 in &bits {
        for &t1 in &bits {
            for &t2 in &bits {
                for &t3 in &bits {
                    for &t4 in &bits {
                        let c5 = d(t0, t1) + d(t1, t2) + d(t2, t3) + d(t3, t4) + d(t4, t0);
                        assert_eq!(c5 % 2, 0);
                        assert!(c5 <= 4);
                    }
                }
            }
        }
    }
    assert_eq!(d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, false), 4);
    assert_eq!(d(false, true) + d(true, false) + d(false, true) + d(true, false), 4);
    assert_eq!(
        d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, true) + d(true, false),
        6
    );
    for &t0 in &bits {
        for &t1 in &bits {
            for &t2 in &bits {
                for &t3 in &bits {
                    for &t4 in &bits {
                        for &t5 in &bits {
                            for &t6 in &bits {
                                let c7 = d(t0, t1) + d(t1, t2) + d(t2, t3) + d(t3, t4) + d(t4, t5) + d(t5, t6) + d(t6, t0);
                                assert_eq!(c7 % 2, 0);
                                assert!(c7 <= 6);
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(
        d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, true) + d(true, false) + d(false, false),
        6
    );
    let nums = [9u32, 23, 43, 69, 101, 139];
    for (i, k) in (2u32..=7).enumerate() {
        assert_eq!(cleared(k), nums[i]);
        assert_eq!(poly_num(k), nums[i]);
    }
    assert_eq!(poly_num(2), 3 * 3);
    assert!(poly_num(2) * 4 < poly_num(3) * 3);
    assert!(poly_num(3) * 5 < poly_num(4) * 4);
    assert!(poly_num(4) * 6 < poly_num(5) * 5);
    assert!(poly_num(5) * 7 < poly_num(6) * 6);
    assert!(poly_num(6) * 8 < poly_num(7) * 7);
    assert_eq!(0u32, 0);
    assert_ne!(0u32, 1);
}

#[test]
fn paper003_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("lean4/CognitiveWarfare/Paper003Bell.lean");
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
    assert_eq!(names.len(), 27);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M04-";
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
    assert_eq!(found.len(), 7, "expected 7 CW-M04 nodes, got {found:?}");

    let tmp = std::env::temp_dir().join("cw_paper003_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.Paper003Bell\n");
    for name in &names {
        script.push_str(&format!("#print axioms Paper003Bell.{name}\n"));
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
