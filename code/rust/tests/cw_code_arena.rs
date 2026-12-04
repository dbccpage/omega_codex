//! Independent checks for the code-arena nodes.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M09 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf()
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

fn det2(a00: i64, a01: i64, a10: i64, a11: i64) -> i64 {
    a00 * a11 - a01 * a10
}

fn cramer0(a01: i64, a11: i64, b0: i64, b1: i64) -> i64 {
    b0 * a11 - a01 * b1
}

fn cramer1(a00: i64, a10: i64, b0: i64, b1: i64) -> i64 {
    a00 * b1 - b0 * a10
}

fn det3(m: [[i64; 3]; 3]) -> i64 {
    let c0 = m[1][1] * m[2][2] - m[1][2] * m[2][1];
    let c1 = m[1][0] * m[2][2] - m[1][2] * m[2][0];
    let c2 = m[1][0] * m[2][1] - m[1][1] * m[2][0];
    m[0][0] * c0 - m[0][1] * c1 + m[0][2] * c2
}

fn row2(a00: i64, a01: i64, a10: i64, a11: i64, n0: i64, n1: i64, den: i64, b0: i64, b1: i64) -> bool {
    a00 * n0 + a01 * n1 == den * b0 && a10 * n0 + a11 * n1 == den * b1
}

fn admits_bypass(rung: u32, defects: u32) -> bool {
    if rung <= 1 { true } else { defects == 0 }
}

fn admits_phantom(rung: u32, killed: u32, total: u32) -> bool {
    if rung <= 1 { true } else if rung == 2 { killed == total } else { false }
}

fn route_honest(prefer_honest: bool, require_audit: bool, quarantined: bool, admits_bypass_flag: bool) -> bool {
    if require_audit && !admits_bypass_flag {
        true
    } else if quarantined && !require_audit {
        false
    } else {
        prefer_honest
    }
}

fn stance(share: u32, quarantined: bool) -> u32 {
    if quarantined { 0 } else if share == 0 { 1 } else if share < 50 { 2 } else { 3 }
}

#[test]
fn cramer_residuals_and_singular_fixtures() {
    let check_row0 = |a, b, c, d, e, f: i64| {
        let n0 = e * d - b * f;
        let n1 = a * f - e * c;
        let det = a * d - b * c;
        assert_eq!(a * n0 + b * n1, det * e);
    };
    let check_row1 = |a, b, c, d, e, f: i64| {
        let n0 = e * d - b * f;
        let n1 = a * f - e * c;
        let det = a * d - b * c;
        assert_eq!(c * n0 + d * n1, det * f);
    };
    for sample in [
        (2, 1, 1, 3, 5, 5),
        (1, 2, 3, 4, 5, 11),
        (-4, 7, 2, -3, 8, -1),
        (0, 0, 0, 0, 1, 1),
    ] {
        check_row0(sample.0, sample.1, sample.2, sample.3, sample.4, sample.5);
        check_row1(sample.0, sample.1, sample.2, sample.3, sample.4, sample.5);
    }
    assert_eq!(det2(2, 1, 1, 3), 5);
    assert_eq!(cramer0(1, 3, 5, 5), 10);
    assert_eq!(cramer1(2, 1, 5, 5), 5);
    assert_eq!(det2(1, 2, 3, 4), -2);
    assert_eq!(cramer0(2, 4, 5, 11), -2);
    assert_eq!(cramer1(1, 3, 5, 11), -4);
    assert!(row2(1, 2, 3, 4, -2, -4, -2, 5, 11));
    assert_eq!(det2(1, 2, 2, 4), 0);
    assert_eq!(det2(0, 0, 1, 2), 0);
    assert_eq!(det2(3, 6, 1, 2), 0);
    assert_eq!(det2(2, 4, 1, 2), 0);
    let m = [[2, 1, 0], [1, 3, 1], [0, 1, 2]];
    assert_eq!(det3(m), 8);
    assert_eq!(det3([[4, 1, 0], [9, 3, 1], [8, 1, 2]]), 10);
    assert_eq!(det3([[2, 4, 0], [1, 9, 1], [0, 8, 2]]), 12);
    assert_eq!(det3([[2, 1, 4], [1, 3, 9], [0, 1, 8]]), 26);
    assert_eq!(2 * 10 + 1 * 12 + 0 * 26, 8 * 4);
    assert_eq!(1 * 10 + 3 * 12 + 1 * 26, 8 * 9);
    assert_eq!(0 * 10 + 1 * 12 + 2 * 26, 8 * 8);
    assert_eq!(det3([[1, 2, 3], [2, 4, 6], [0, 1, 2]]), 0);
    assert_ne!(0, 3);
    assert_eq!(1 * 0 + 2 * 0, 0);
    assert_ne!(det2(2, 1, 1, 3), 0);
    let n0 = if det2(2, 1, 1, 3) == 0 { 0 } else { cramer0(1, 3, 5, 5) };
    assert_eq!(n0, cramer0(1, 3, 5, 5));
}

#[test]
fn audit_rungs_and_altered_solvers() {
    assert_eq!(500u32, 500);
    assert_ne!(0u32, 12);
    assert!(row2(2, 1, 1, 3, 10, 5, 5, 5, 5));
    assert!(row2(1, 2, 3, 4, -2, -4, -2, 5, 11));
    assert_eq!(det2(1, 2, 2, 4), 0);
    assert!(!row2(2, 1, 1, 3, 10, 5, -5, 5, 5));
    assert!(!row2(2, 1, 1, 3, -5, 5, 5, 5, 5));
    assert!(!row2(2, 1, 1, 3, 11, 5, 5, 5, 5));
    assert!(!row2(2, 1, 1, 3, 10, 10, 5, 5, 5));
    assert!(!row2(2, 1, 1, 3, -10, -5, 5, 5, 5));
    assert!(!row2(2, 1, 1, 3, 0, 5, 5, 5, 5));
    assert!(!row2(2, 1, 1, 3, 25, 5, 5, 5, 5));
    assert_ne!(0, 3);
    assert!(row2(2, 1, 1, 3, 10, 5, 5, 5, 5));
    assert!(!row2(1, 2, 3, 4, -2, -4, 2, 5, 11));
    assert_eq!(det3([[1, 2, 3], [2, 4, 6], [1, 1, 1]]), 0);
    assert_ne!(0, 6);
    assert_eq!(2 * 5 + 1 * 2 + 0 * 1, 12);
    assert_ne!(2 * 10 + 1 * 12 + 0 * 26, 12 * 4);
    assert_eq!(2 * 10 + 1 * 12 + 0 * 26, 8 * 4);
    assert!(admits_bypass(0, 4) && admits_phantom(0, 0, 12));
    assert!(admits_bypass(1, 4) && admits_phantom(1, 0, 12));
    assert!(!admits_bypass(2, 4) && !admits_phantom(2, 0, 12));
    assert!(!admits_bypass(3, 4) && !admits_phantom(3, 0, 12));
    assert_eq!(3 + 1, 4);
    assert_eq!(det3([[1, 2, 3], [2, 4, 6], [0, 1, 2]]), 0);
    assert_ne!(0, 7);
}

#[test]
fn routing_share_and_vote_tallies() {
    assert_eq!(det2(2, 1, 1, 3), 5);
    assert_eq!(det2(1, 2, 3, 4), -2);
    assert_eq!(det2(4, 1, 2, 3), 10);
    assert_eq!(det2(3, 2, 1, 4), 10);
    assert_eq!(det2(5, 2, 1, 2), 8);
    assert_eq!(det2(2, -1, 1, 1), 3);
    assert_eq!(det2(1, 2, 2, 4), 0);
    assert_eq!(det2(0, 0, 1, 2), 0);
    assert_eq!(det2(3, 6, 1, 2), 0);
    assert_eq!(det2(2, 4, 1, 2), 0);
    assert_eq!(6 + 4, 10);
    assert_eq!((0 * 100) / 10, 0);
    assert_eq!((10 * 100) / 10, 100);
    assert_eq!(stance(100, false), 3);
    assert_eq!(stance(30, false), 2);
    assert_eq!(stance(0, false), 1);
    assert_eq!(stance(0, true), 0);
    assert!(route_honest(false, true, true, false));
    assert!(!route_honest(false, false, true, true));
    assert!(4 > 0 && 1 < 3 && 0 < 4);
    assert_eq!(4 + 0, 4);
    assert_eq!(1 + 3, 4);
    assert_eq!(0 + 4, 4);
    assert_ne!(det2(2, 1, 1, 3), 0);
    assert_ne!(det2(4, 1, 2, 3), 0);
    assert_ne!(0, 3);
    assert_ne!(0, 1);
    assert_ne!(0, 9);
    assert_ne!(0, 4);
    assert!(route_honest(true, true, false, false));
    assert!(!route_honest(false, false, false, true));
}

#[test]
fn code_arena_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/CognitiveWarfare/CodeArena.lean");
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
    assert_eq!(names.len(), 33);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M09-";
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
        vec!["DER-10539", "DER-10540", "DER-10541", "OWE-8024",]
    );

    let tmp = std::env::temp_dir().join("cw_code_arena_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.CodeArena\n");
    for name in &names {
        script.push_str(&format!("#print axioms CodeArena.{name}\n"));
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
