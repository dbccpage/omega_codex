//! Independent checks for prefix budgets, window ticks, and planner fixtures.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M14 node id leaves the allowed bands.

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

fn rust_reject(before: usize, remaining: usize, charge: usize) -> bool {
    remaining > before || charge > before - remaining
}

fn sum_reject(before: usize, remaining: usize, charge: usize) -> bool {
    remaining + charge > before
}

fn run_rust(initial: usize, steps: &[(usize, usize)]) -> Option<usize> {
    let mut spent = 0usize;
    let mut before = initial;
    for &(remaining, charge) in steps {
        if rust_reject(before, remaining, charge) {
            return None;
        }
        spent += charge;
        before = remaining;
    }
    Some(spent)
}

fn run_sum(initial: usize, steps: &[(usize, usize)]) -> Option<usize> {
    let mut spent = 0usize;
    let mut before = initial;
    for &(remaining, charge) in steps {
        if sum_reject(before, remaining, charge) {
            return None;
        }
        spent += charge;
        if spent + remaining > initial {
            return None;
        }
        before = remaining;
    }
    Some(spent)
}

fn last_tick(initial: usize, growth: usize, margin: usize, horizon: usize) -> Option<usize> {
    if initial >= margin {
        None
    } else if growth == 0 {
        Some(horizon)
    } else {
        let last = (margin - initial - 1) / growth;
        Some(if last >= horizon { horizon } else { last })
    }
}

fn clip(tick: usize, lag: usize) -> usize {
    tick.saturating_sub(lag)
}

fn skip(tick: usize, lag: usize) -> Option<usize> {
    tick.checked_sub(lag)
}

fn initial_classes(reports: &[usize]) -> Vec<usize> {
    let mut ids = Vec::new();
    let mut seen = Vec::new();
    for &report in reports {
        if let Some(i) = seen.iter().position(|&x| x == report) {
            ids.push(i);
        } else {
            ids.push(seen.len());
            seen.push(report);
        }
    }
    ids
}

fn successors(classes: &[usize], updates: &[Vec<usize>], state: usize) -> Vec<usize> {
    updates
        .iter()
        .map(|row| classes[row[state]])
        .collect()
}

fn refine_once(classes: &[usize], updates: &[Vec<usize>]) -> Vec<usize> {
    let mut ids = Vec::new();
    let mut seen: Vec<(usize, Vec<usize>)> = Vec::new();
    for i in 0..classes.len() {
        let sig = (classes[i], successors(classes, updates, i));
        if let Some(k) = seen.iter().position(|item| item == &sig) {
            ids.push(k);
        } else {
            ids.push(seen.len());
            seen.push(sig);
        }
    }
    ids
}

fn partition(reports: &[usize], updates: &[Vec<usize>]) -> Vec<usize> {
    let mut classes = initial_classes(reports);
    for _ in 0..6 {
        let next = refine_once(&classes, updates);
        if next == classes {
            break;
        }
        classes = next;
    }
    classes
}

fn bit_at(n: usize, i: usize) -> bool {
    ((n >> (2 - i)) & 1) == 1
}

fn table_bit(table: usize, slot: usize) -> bool {
    if slot == 0 {
        ((table >> 1) & 1) == 1
    } else {
        (table & 1) == 1
    }
}

fn decoder_exists(reports: usize, question: usize) -> bool {
    (0..4).any(|table| {
        (0..3).all(|i| {
            let slot = if bit_at(reports, i) { 1 } else { 0 };
            table_bit(table, slot) == bit_at(question, i)
        })
    })
}

fn has_collision(reports: usize, question: usize) -> bool {
    (0..3).any(|i| {
        (0..3).any(|j| {
            bit_at(reports, i) == bit_at(reports, j) && bit_at(question, i) != bit_at(question, j)
        })
    })
}

#[test]
fn guarded_query_numerals() {
    for b in 0..8 {
        for r in 0..8 {
            for c in 0..8 {
                assert_eq!(rust_reject(b, r, c), sum_reject(b, r, c));
            }
        }
    }
    assert_eq!(run_rust(0, &[]), Some(0));
    assert_eq!(run_sum(0, &[]), Some(0));
    let lift = [(5, 0), (4, 1), (4, 0), (2, 1)];
    assert_eq!(run_rust(5, &lift), Some(2));
    assert_eq!(run_sum(5, &lift), Some(2));
    assert!(0 + 5 <= 5 && 1 + 4 <= 5 && 2 + 2 <= 5);
    assert_eq!(run_rust(5, &[(4, 2)]), None);
    assert!(rust_reject(5, 4, 2) && sum_reject(5, 4, 2));
    for initial in 0..=3 {
        for encoded in 0..4096usize {
            let steps: [(usize, usize); 3] = std::array::from_fn(|k| {
                (
                    (encoded >> (4 * k)) & 3,
                    (encoded >> (4 * k + 2)) & 3,
                )
            });
            assert_eq!(run_rust(initial, &steps), run_sum(initial, &steps));
        }
    }
    assert_eq!(27 * 27 * 8 * 3 * (1 + 2 + 4 + 8), 262_440);

    assert_eq!(5 - (-1), 6);
    assert!(6 > 5 && !(6 > 6) && -1 <= 5);
    assert!(false == false && false != true);
    assert_eq!(last_tick(1, 2, 14, 100), Some(6));
    assert_eq!(last_tick(1, 2, 13, 100), Some(5));
    assert_eq!(last_tick(1, 2, 14, 5), Some(5));
    assert_eq!(last_tick(1, 2, 1, 100), None);
    assert_eq!(last_tick(0, 0, 1, 0), Some(0));
    assert_eq!(2 + 1, 3);
    assert_eq!(2 + 4, 6);
    assert_eq!(1 + 2 * 3, 7);
    assert_eq!(1 + 2 * 6, 13);
    assert!(7 < 14 && 13 < 14 && !(13 < 13));

    assert_eq!(1 + 2, 3);
    assert_ne!(3, 0);
    assert_eq!(clip(3, 5), 0);
    assert_eq!(skip(3, 5), None);
    assert_eq!(skip(5, 5), Some(0));
    assert_eq!(skip(6, 5), Some(1));
    assert_eq!(44 - 40, 4);
    assert_eq!(-1 - -2, 1);
    assert_eq!(4 + 1, 5);
    assert!(5 < 40 && 5 < 45);
    assert_eq!(2 * 5 * 2, 1 * 5 * 4);
    assert_eq!(0 * 5, 0);
    assert_eq!(2 * 1 * 5, 2 * 5 * 1);
    assert_eq!(partition(&[0, 0, 1, 1], &[vec![0, 1, 2, 3]]), vec![0, 0, 1, 1]);
    assert_eq!(
        partition(&[0, 0, 1, 1], &[vec![0, 1, 2, 3], vec![0, 2, 1, 3]]),
        vec![0, 1, 2, 3]
    );
    assert_eq!(
        partition(&[0, 0, 0, 1], &[vec![1, 1, 3, 3], vec![0, 2, 2, 3]]),
        vec![0, 1, 2, 3]
    );
    assert_eq!(partition(&[3, 4, 3], &[]), vec![0, 1, 0]);
    assert_eq!(partition(&[], &[vec![]]), Vec::<usize>::new());
    assert_eq!(1 << 0, 1);
    assert!(1 < 2 && (1 << 1) == 2 && 2 < 4 && (1 << 2) == 4);
    assert_eq!(2 + 4, 6);
    assert!(9 < 10 && !(10 < 10) && -1 < 0 && 6 > 5);
    let low = (1u128 << 72, 0u128);
    let (sum_lo, carry) = low.1.overflowing_add(low.1);
    let sum_hi = low.0 + low.0 + u128::from(carry);
    assert_eq!((sum_hi, sum_lo), (1u128 << 73, 0u128));
    assert!(((1u128 << 73) - 1, u128::MAX) < (1u128 << 73, 0u128));
    assert_eq!([1, 3][1], 3);
    assert_eq!([3, 1][1], 1);
    assert!([0].contains(&0));
    assert!(Vec::<usize>::new().is_empty());
    let mut high = 0;
    for n in 0..4 {
        if ((n >> 1) & 1) == 1 {
            high += 1;
        }
    }
    assert_eq!(high, 2);
    assert_eq!([0, 0, 0].iter().collect::<std::collections::BTreeSet<_>>().len(), 1);
    let mut accept_all = true;
    let mut accept_present = true;
    let mut accept_false = true;
    for bits in 0..16usize {
        let all_four = (0..4).all(|i| ((bits >> (3 - i)) & 1) == 1);
        accept_all &= !true || all_four;
        accept_present &= !all_four || all_four;
        accept_false &= !false || all_four;
    }
    assert!(!accept_all && accept_present && accept_false);
    assert!(-1 < 0);
    for reports in 0..8 {
        for question in 0..8 {
            assert_eq!(decoder_exists(reports, question), !has_collision(reports, question));
        }
    }
    assert_eq!(8 * 8, 64);
}

#[test]
fn guarded_query_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/CognitiveWarfare/GuardedQuery.lean");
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
    assert_eq!(names.len(), 38);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M14-";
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
        vec!["DER-10556", "DER-10557", "DER-10558", "OWE-8029",]
    );

    let tmp = std::env::temp_dir().join("cw_guarded_query_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.GuardedQuery\n");
    for name in &names {
        script.push_str(&format!("#print axioms GuardedQuery.{name}\n"));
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
    assert!(!stdout.trim().is_empty(), "axiom print was empty\n{stderr}");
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
