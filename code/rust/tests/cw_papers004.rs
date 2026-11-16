//! Independent checks for the papers 004-008 node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M05 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir
}

fn idx3(l: bool, c: bool, r: bool) -> u32 {
    (if l { 4 } else { 0 }) + (if c { 2 } else { 0 }) + (if r { 1 } else { 0 })
}

fn on(rule: u32, l: bool, c: bool, r: bool) -> bool {
    (rule / (1u32 << idx3(l, c, r))) % 2 == 1
}

fn step4(rule: u32, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> (bool, bool, bool, bool) {
    (
        on(rule, a, b, c),
        on(rule, b, c, d),
        on(rule, c, d, e),
        on(rule, d, e, f),
    )
}

fn step2(rule: u32, a: bool, b: bool, c: bool, d: bool) -> (bool, bool) {
    (on(rule, a, b, c), on(rule, b, c, d))
}

fn evolve(rule: u32, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> (bool, bool) {
    let (w, x, y, z) = step4(rule, a, b, c, d, e, f);
    step2(rule, w, x, y, z)
}

fn fut_or(rule: u32, a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> bool {
    let (x, y) = evolve(rule, a, b, c, d, e, f);
    x || y
}

fn pop3(a: bool, b: bool, c: bool) -> u32 {
    u32::from(a) + u32::from(b) + u32::from(c)
}

fn connected(a: bool, b: bool, c: bool) -> bool {
    pop3(a, b, c) >= 2
}

fn edge01(a: bool) -> bool {
    a
}

fn par3(a: bool, b: bool, c: bool) -> u32 {
    pop3(a, b, c) % 2
}

fn reachable(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> bool {
    (a == d && b == e && c == f)
        || (a == d && b == f && c == e)
        || (a == f && b == e && c == d)
        || (a == e && b == d && c == f)
        || (a == e && b == f && c == d)
        || (a == f && b == d && c == e)
}

fn sym_pop(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> u32 {
    pop3(a != d, b != e, c != f)
}

fn signed(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> i32 {
    pop3(d, e, f) as i32 - pop3(a, b, c) as i32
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

fn bits6(i: u32) -> (bool, bool, bool, bool, bool, bool) {
    (
        i & 1 != 0,
        i & 2 != 0,
        i & 4 != 0,
        i & 8 != 0,
        i & 16 != 0,
        i & 32 != 0,
    )
}

#[test]
fn papers004_fixtures_recompute() {
    assert_eq!(80 + 20, 100);
    assert_eq!(120 + -20, 100);
    assert_eq!(80 + 20, 120 + -20);
    assert!(0 <= 80 && 0 <= 20);
    assert!(!(0 <= 120 && 0 <= -20));

    assert_eq!(
        (false || false, false || true, false || false),
        (false || false, true || false, false || false)
    );
    assert!(fut_or(30, false, false, false, true, false, false));
    assert!(!fut_or(30, false, false, true, false, false, false));
    assert_eq!(
        (false || false, false || true, false || true),
        (false || false, true || false, true || false)
    );
    assert!(fut_or(110, false, false, false, true, false, true));
    assert!(!fut_or(110, false, false, true, false, true, false));

    for i in 0..64u32 {
        let (a, b, c, d, e, f) = bits6(i);
        assert_eq!(evolve(90, a, b, c, d, e, f).0, on(90, a, c, e));
        assert_eq!(!evolve(90, a, b, c, d, e, f).0, on(165, !a, !c, !e));
        assert_eq!(reachable(a, b, c, d, e, f), pop3(a, b, c) == pop3(d, e, f));
        if (a, b, c) != (d, e, f) {
            let s = sym_pop(a, b, c, d, e, f);
            assert!(s == 1 || s == 2 || s == 3);
        }
        assert_eq!(signed(a, b, c, d, e, f).rem_euclid(2), (sym_pop(a, b, c, d, e, f) as i32).rem_euclid(2));
        if pop3(a, b, c) == pop3(d, e, f) {
            assert_eq!(connected(a, b, c), connected(d, e, f));
            assert_eq!(par3(a, b, c), par3(d, e, f));
        }
    }

    assert_eq!(2 * 2 * 2, 8);
    assert_eq!(pop3(false, false, false), 0);
    assert_eq!(pop3(true, false, false), 1);
    assert_eq!(pop3(true, true, false), 2);
    assert_eq!(pop3(true, true, true), 3);
    for i in 0..8u32 {
        let (a, b, c, _, _, _) = bits6(i);
        assert!(pop3(a, b, c) <= 3);
    }
    assert_eq!(connected(false, false, false), connected(true, false, false));
    assert_ne!(pop3(false, false, false), pop3(true, false, false));
    assert_eq!(pop3(true, false, false), pop3(false, true, false));
    assert_ne!(edge01(true), edge01(false));
    assert_eq!(edge01(true), edge01(true));
    assert_ne!(pop3(true, false, false), pop3(true, true, false));
    assert_eq!(par3(false, false, false), par3(true, true, false));
    assert_ne!(pop3(false, false, false), pop3(true, true, false));

    let mut seen = [false; 8];
    let mut stack = vec![0u32];
    seen[0] = true;
    while let Some(i) = stack.pop() {
        let (a, b, c, _, _, _) = bits6(i);
        for j in 0..8u32 {
            if seen[j as usize] {
                continue;
            }
            let (d, e, f, _, _, _) = bits6(j);
            if pop3(a, b, c) == pop3(d, e, f) || edge01(a) == edge01(d) {
                seen[j as usize] = true;
                stack.push(j);
            }
        }
    }
    assert!(seen.iter().all(|flag| *flag));

    assert_eq!(sym_pop(false, false, false, true, false, false), 1);
    assert_eq!(sym_pop(false, false, false, true, true, false), 2);
    assert_eq!(sym_pop(false, false, false, true, true, true), 3);
    assert_eq!(
        sym_pop(false, false, false, true, false, false),
        sym_pop(true, true, true, true, true, false)
    );
    assert_eq!(signed(false, false, false, true, false, false), 1);
    assert_eq!(signed(true, true, true, true, true, false), -1);
}

#[test]
fn papers004_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("lean4/CognitiveWarfare/Papers004to008.lean");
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
    assert_eq!(names.len(), 34);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M05-";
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
            "DER-10521",
            "DER-10522",
            "DER-10523",
            "DER-10524",
            "OWE-8012",
            "OWE-8013",
            "OWE-8014",
        ]
    );

    let tmp = std::env::temp_dir().join("cw_papers004_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.Papers004to008\n");
    for name in &names {
        script.push_str(&format!("#print axioms Papers004to008.{name}\n"));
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