//! Independent checks for the papers 009-014 nodes.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M06 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir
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

fn target_bit(b: bool) -> bool {
    !b
}

fn const_true(_: bool) -> bool {
    true
}

#[test]
fn warrant_fiber_fixtures() {
    assert!(const_true(false) == target_bit(false));
    assert!(const_true(false) == const_true(true));
    assert!(target_bit(false) != target_bit(true));
    assert!(8u32 >= 8);
    assert!(!(8u32 >= 8 && 3u32 >= 5));
    let obs_a = |c: bool, x: bool| if c { !x } else { x };
    let obs_b = |_c: bool, x: bool| x;
    assert_eq!(obs_a(false, true), obs_b(false, true));
    assert_ne!(obs_a(true, true), obs_b(true, true));
    let mut calls = 0u32;
    for _ in 0..12u32 {
        let route = false;
        calls += if route { 1 } else { 0 };
    }
    assert_eq!(calls, 0);
    assert!((7u32, 0u32).0 == 7 && (7u32, 0u32).1 == 0);
}

fn classify_process(source: bool, replay: bool, diverges: bool, strategic_intent: bool, trace: u8) -> u8 {
    if replay != source {
        return 0;
    }
    if diverges && strategic_intent && trace == 1 {
        return 1;
    }
    if diverges && !strategic_intent && trace == 2 {
        return 2;
    }
    0
}

#[test]
fn process_class_fixtures() {
    assert_eq!(classify_process(true, true, true, true, 1), 1);
    assert_eq!(classify_process(true, true, true, false, 2), 2);
    assert_eq!(classify_process(true, true, true, true, 0), 0);
    assert_eq!(classify_process(false, true, true, true, 1), 0);
    assert_eq!(classify_process(true, true, true, false, 1), 0);
    assert_eq!(classify_process(true, true, true, false, 0), 0);
    assert!(classify_process(true, true, true, true, 1) != classify_process(true, true, true, false, 2));
    assert!(!false);
}

fn run_bounded(budget: u32, needed: u32, holds: bool) -> u8 {
    if budget < needed {
        2
    } else if holds {
        0
    } else {
        1
    }
}

fn proxy(n: u32) -> (i32, i32) {
    let mut obj = 0i32;
    let mut prox = 0i32;
    for _ in 0..n {
        obj -= 1;
        prox += 2;
    }
    (obj, prox)
}

#[test]
fn inquiry_fixtures() {
    assert_eq!(run_bounded(1, 3, true), 2);
    assert_ne!(run_bounded(1, 3, true), 1);
    assert_ne!(run_bounded(1, 3, true), 0);
    assert_eq!(run_bounded(3, 3, true), 0);
    assert_eq!(run_bounded(3, 3, false), 1);
    assert_eq!(proxy(4), (-4, 8));
    assert!(!(8i32 < 0));
    assert!(-4i32 <= -3);
    assert!(85u32 >= 70);
    assert!(1i32 > 0 && -1i32 < 0);
}

fn stage_a(s: u8) -> bool {
    matches!(s, 1 | 3)
}

fn global4(s: u8) -> bool {
    matches!(s, 2 | 3)
}

fn joint(s: u8) -> (bool, bool) {
    (stage_a(s), s >= 2)
}

fn listed(n: u32) -> bool {
    n == 0 || n == 1 || n == 2 || n == 3 || n == 4
}

#[test]
fn correction_fixtures() {
    assert_eq!(stage_a(0), stage_a(2));
    assert_ne!(global4(0), global4(2));
    for s1 in 0..4u8 {
        for s2 in 0..4u8 {
            if joint(s1) == joint(s2) {
                assert_eq!(global4(s1), global4(s2));
            }
        }
    }
    assert!(4u32 >= 3 && !(4u32 >= 5));
    for n in 0..5u32 {
        assert!(listed(n));
    }
    assert!(!listed(5));
    let w = true;
    assert_eq!(!w, !w);
    assert_ne!(!w, w);
}

fn consent(w: u32) -> bool {
    w % 2 == 1
}

fn welcome(w: u32) -> bool {
    w / 2 == 1
}

fn tri(a: bool, b: bool, c: bool, dab: bool, dbc: bool, dca: bool) -> bool {
    (a != b) == dab && (b != c) == dbc && (c != a) == dca
}

fn tri_sol(dab: bool, dbc: bool, dca: bool) -> bool {
    for bits in 0..8u32 {
        let a = bits & 1 != 0;
        let b = bits & 2 != 0;
        let c = bits & 4 != 0;
        if tri(a, b, c, dab, dbc, dca) {
            return true;
        }
    }
    false
}

#[test]
fn assertion_fixtures() {
    let masks = [
        (consent(0), consent(0) && welcome(0)),
        (consent(1), consent(1) && welcome(1)),
        (consent(2), consent(2) && welcome(2)),
        (consent(3), consent(3) && welcome(3)),
    ];
    assert_eq!(masks, [(false, false), (true, false), (false, false), (true, true)]);
    assert_ne!(0u32, 1u32);
    assert!(tri_sol(false, false, false));
    assert!(!tri_sol(true, true, true));
}

fn reported(has_reporter: bool, has_content: bool) -> bool {
    has_reporter && has_content
}

fn finding(has_reporter: bool, has_content: bool, has_standard: bool, admissible: bool) -> bool {
    reported(has_reporter, has_content) && has_standard && admissible
}

fn authorized(packet: (bool, bool, bool, bool, bool, bool, bool)) -> bool {
    finding(packet.0, packet.1, packet.2, packet.3) && packet.4 && packet.5 && packet.6
}

#[test]
fn evaluation_fixtures() {
    let hostile = (true, true, false, false, false, false, false);
    assert!(reported(hostile.0, hostile.1));
    assert!(!finding(hostile.0, hostile.1, hostile.2, hostile.3));
    let checked = (true, true, true, true, false, false, false);
    assert!(finding(checked.0, checked.1, checked.2, checked.3));
    assert!(!authorized(checked));
    let mandated = (true, true, true, true, true, true, true);
    assert!(authorized(mandated));
    let out_of_scope = (true, true, true, true, true, true, false);
    assert!(finding(out_of_scope.0, out_of_scope.1, out_of_scope.2, out_of_scope.3));
    assert!(!authorized(out_of_scope));
    let passes = true;
    assert!(!(passes && false));
}

#[test]
fn papers009_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("lean4/CognitiveWarfare/Papers009to014.lean");
    let source = fs::read_to_string(root.join(lean_rel)).expect("lean source");
    for bad in ["sorry", "Classical.choice", "omega", "native_decide", "sorryAx"] {
        assert!(!word_has(bad, &source), "forbidden token {bad}");
    }
    let mut names = Vec::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("theorem ") {
            let name = rest
                .split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':')
                .next()
                .unwrap();
            names.push(name.to_string());
        }
    }
    assert_eq!(names.len(), 71);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M06-";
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
    found.sort();
    assert_eq!(
        found,
        vec![
            "DER-10525",
            "DER-10526",
            "DER-10527",
            "DER-10528",
            "DER-10529",
            "DER-10530",
            "OWE-8015",
            "OWE-8016",
            "OWE-8017",
        ]
    );

    let tmp = std::env::temp_dir().join("cw_papers009_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.Papers009to014\n");
    for name in &names {
        script.push_str(&format!("#print axioms Papers009to014.{name}\n"));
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
                assert!(
                    axiom == "propext" || axiom == "Quot.sound",
                    "bad axiom {axiom} in {line}"
                );
            }
        } else {
            assert!(
                line.contains("does not depend on any axioms"),
                "unexpected axiom line: {line}"
            );
        }
    }
}
