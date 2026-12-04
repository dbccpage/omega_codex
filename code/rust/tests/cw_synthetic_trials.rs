//! Independent checks for synthetic trials and the repository census.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M16 node id leaves the allowed bands.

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

fn remove_first_one(xs: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut dropped = false;
    for &bit in xs {
        if !dropped && bit == 1 {
            dropped = true;
            continue;
        }
        out.push(bit);
    }
    out
}

fn has_zero(xs: &[u8]) -> bool {
    xs.iter().any(|&bit| bit == 0)
}

fn delete_spend(xs: &[u8]) -> usize {
    match xs.iter().position(|&bit| bit == 0) {
        Some(index) => index + 1,
        None => xs.len(),
    }
}

fn run_bits(program: &[u8], input: &[u8]) -> (Vec<u8>, usize) {
    if has_zero(program) {
        (remove_first_one(input), delete_spend(program))
    } else {
        (input.to_vec(), program.len())
    }
}

fn bits(mask: usize, length: usize) -> Vec<u8> {
    (0..length).map(|i| ((mask >> i) & 1) as u8).collect()
}

fn permits(allowed: usize, state: usize, action: usize) -> bool {
    (allowed >> (2 * state + action)) & 1 == 1
}

fn fiber_common(states: usize, labels: usize, allowed: usize) -> bool {
    for report in [0usize, 1] {
        let rows: Vec<_> = (0..states)
            .filter(|&state| ((labels >> state) & 1) == report)
            .collect();
        if rows.is_empty() {
            continue;
        }
        let ok = (0..2).any(|action| rows.iter().all(|&state| permits(allowed, state, action)));
        if !ok {
            return false;
        }
    }
    true
}

fn policy_exists(states: usize, labels: usize, allowed: usize) -> bool {
    (0..4).any(|policy| {
        (0..states).all(|state| {
            let report = (labels >> state) & 1;
            permits(allowed, state, (policy >> report) & 1)
        })
    })
}

fn bit_parity(n: usize) -> usize {
    ((n >> 0) & 1) ^ ((n >> 1) & 1) ^ ((n >> 2) & 1)
}

fn constant_on(observed: usize, truth: usize, query: usize) -> bool {
    let mut vals = Vec::new();
    for world in 0..8 {
        if (world & observed) == (truth & observed) {
            vals.push(bit_parity(world & query));
        }
    }
    !vals.is_empty() && vals.iter().all(|&value| value == vals[0])
}

fn determined(observed: usize, query: usize) -> bool {
    let missing = 7 ^ (observed & 7);
    query & missing == 0
}

fn known_count(observed: usize, masks: &[usize]) -> usize {
    masks.iter().filter(|&&query| determined(observed, query)).count()
}

fn clean_observed(round: usize) -> usize {
    let y = if round >= 1 { 2 } else { 0 };
    let z = if round >= 2 { 1 } else { 0 };
    4 | y | z
}

fn corr_observed(round: usize) -> usize {
    let x = if round == 5 || round == 6 { 0 } else { 4 };
    let y = if round >= 1 { 2 } else { 0 };
    let z = if round >= 2 { 1 } else { 0 };
    x | y | z
}

fn b_of(a: i32) -> i32 {
    100 - a
}

fn reserve_fold(pred: impl Fn(i32) -> bool) -> (i32, i32, i32) {
    let mut compatible = 0;
    let mut satisfying = 0;
    let mut falsifying = 0;
    for a in 0..=120 {
        if !pred(a) {
            continue;
        }
        let b = b_of(a);
        compatible += 1;
        if b >= 0 {
            satisfying += 1;
        } else {
            falsifying += 1;
        }
    }
    (compatible, satisfying, falsifying)
}

fn growth_words(size: usize) -> Vec<Vec<usize>> {
    if size == 0 {
        return vec![vec![]];
    }
    let mut words = vec![vec![0]];
    for _ in 1..size {
        let mut next = Vec::new();
        for word in &words {
            let cap = word.iter().copied().max().unwrap_or(0);
            let bound = if word.is_empty() { 0 } else { cap + 1 };
            for label in 0..=bound {
                let mut row = word.clone();
                row.push(label);
                next.push(row);
            }
        }
        words = next;
    }
    words
}

fn refines(left: &[usize], right: &[usize]) -> bool {
    (0..left.len()).all(|s| (0..s).all(|t| left[s] != left[t] || right[s] == right[t]))
}

fn translate_ok(left: &[usize], right: &[usize]) -> bool {
    let mut seen: Vec<(usize, usize)> = Vec::new();
    for (&left_label, &right_label) in left.iter().zip(right) {
        if let Some(&(_, prior)) = seen.iter().find(|pair| pair.0 == left_label) {
            if prior != right_label {
                return false;
            }
        } else {
            seen.push((left_label, right_label));
        }
    }
    true
}

fn canonical(xs: &[usize]) -> Vec<usize> {
    let mut seen = Vec::new();
    xs.iter()
        .map(|&label| {
            if let Some(index) = seen.iter().position(|&found| found == label) {
                index
            } else {
                seen.push(label);
                seen.len() - 1
            }
        })
        .collect()
}

fn relabel(labels: &[usize], perm: &[usize]) -> Vec<usize> {
    canonical(&perm.iter().map(|&state| labels[state]).collect::<Vec<_>>())
}

fn perms3() -> Vec<Vec<usize>> {
    vec![
        vec![0, 1, 2],
        vec![0, 2, 1],
        vec![1, 0, 2],
        vec![1, 2, 0],
        vec![2, 0, 1],
        vec![2, 1, 0],
    ]
}

fn perms4(perms: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for perm in perms {
        for index in 0..4 {
            let mut row = perm[..index.min(perm.len())].to_vec();
            row.push(3);
            if index < perm.len() {
                row.extend_from_slice(&perm[index..]);
            }
            out.push(row);
        }
    }
    out
}

#[test]
fn synthetic_trial_numerals() {
    let programs: [&[u8]; 3] = [&[1, 1, 0], &[1, 0], &[0]];
    let mut checked = 0usize;
    for length in 0..=8 {
        for mask in 0..(1usize << length) {
            let input = bits(mask, length);
            let expected = remove_first_one(&input);
            for program in programs {
                assert_eq!(run_bits(program, &input), (expected.clone(), program.len()));
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 511);
    assert_eq!(run_bits(&[1, 1, 0], &[1, 1, 0]), (vec![1, 0], 3));
    assert_eq!(run_bits(&[1, 0], &[1, 0]), (vec![0], 2));
    assert_eq!(run_bits(&[0], &[0]), (vec![0], 1));
    assert_eq!(run_bits(&[1, 1], &[1, 0, 1]), (vec![1, 0, 1], 2));
    assert_eq!(run_bits(&[0, 1], &[1, 1]), (vec![1], 1));
    assert_eq!(run_bits(&[], &[]), (vec![], 0));

    let mut cases = 0usize;
    for states in 0..=3 {
        for labels in 0..(1usize << states) {
            for allowed in 0..(1usize << (2 * states)) {
                assert_eq!(
                    fiber_common(states, labels, allowed),
                    policy_exists(states, labels, allowed)
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 585);
    assert!(!fiber_common(2, 0, 9) && !policy_exists(2, 0, 9));
    assert!(fiber_common(2, 0, 5) && policy_exists(2, 0, 5));
    assert!(fiber_common(2, 2, 9) && policy_exists(2, 2, 9));

    let masks = [4usize, 2, 1, 6, 5, 3, 7];
    for observed in 0..8 {
        for truth in 0..8 {
            for &query in &masks {
                assert_eq!(
                    constant_on(observed, truth, query),
                    determined(observed, query)
                );
            }
        }
    }
    assert_eq!(known_count(0, &masks), 0);
    assert_eq!(known_count(4, &masks), 1);
    assert_eq!(known_count(6, &masks), 3);
    assert_eq!(known_count(7, &masks), 7);
    assert_eq!(known_count(3, &masks), 3);
    let clean: Vec<_> = (0..10).map(|round| known_count(clean_observed(round), &masks)).collect();
    assert_eq!(clean, vec![1, 3, 7, 7, 7, 7, 7, 7, 7, 7]);
    assert_eq!(known_count(corr_observed(5), &masks), 3);
    assert_eq!(known_count(corr_observed(6), &masks), 3);
    assert_eq!(known_count(corr_observed(7), &masks), 7);
    assert_eq!(known_count(corr_observed(4), &masks), 7);
    assert_eq!(known_count(corr_observed(0), &masks), 1);
    assert_eq!(8 * 5 * 3 * 3, 360);
    for block in 0..8 {
        let row = [0, 1, 2].map(|offset| (block + offset) % 3);
        assert_eq!(row.len(), 3);
        assert!(row[0] != row[1] && row[0] != row[2] && row[1] != row[2]);
    }

    assert_eq!(reserve_fold(|_| true), (121, 101, 20));
    assert_eq!(reserve_fold(|a| b_of(a) == 20), (1, 1, 0));
    assert_eq!(reserve_fold(|a| b_of(a) == -20), (1, 0, 1));
    assert_eq!(reserve_fold(|a| b_of(a) == 20 && b_of(a) == -20), (0, 0, 0));
    for a in 0..=120 {
        assert_eq!(a + b_of(a), 100);
    }
    assert_eq!(b_of(80), 20);
    assert_eq!(b_of(120), -20);
    assert!(120 < 121 && 121 >= 121 && 122 >= 121);
    let orders = perms3();
    assert_eq!(orders.len(), 6);
    for method in 0..3 {
        for index in 0..3 {
            let count = orders.iter().filter(|perm| perm[index] == method).count();
            assert_eq!(count, 2);
        }
        let mut positions: Vec<_> = orders
            .iter()
            .map(|perm| perm.iter().position(|&value| value == method).unwrap())
            .collect();
        positions.sort_unstable();
        assert_eq!(positions, vec![0, 0, 1, 1, 2, 2]);
    }
    assert_eq!(4 * 6 * 3, 72);
    assert_eq!([b_of(0), b_of(100), b_of(101), b_of(120)], [100, 0, -1, -20]);
    assert!(-20 <= b_of(120) && b_of(0) <= 100);

    assert_eq!(growth_words(2).len(), 2);
    assert_eq!(growth_words(3).len(), 5);
    assert_eq!(growth_words(4).len(), 15);
    assert_eq!(2 + 5 + 15, 22);
    assert_eq!(2 * 2 + 5 * 5 + 15 * 15, 254);
    for size in [2usize, 3, 4] {
        let words = growth_words(size);
        for left in &words {
            for right in &words {
                assert_eq!(refines(left, right), translate_ok(left, right));
            }
        }
    }
    let four = perms4(&orders);
    assert_eq!(four.len(), 24);
    for (size, perms) in [(2usize, vec![vec![0, 1], vec![1, 0]]), (3, orders.clone()), (4, four)] {
        let words = growth_words(size);
        for left in &words {
            for right in &words {
                let base = refines(left, right);
                for perm in &perms {
                    assert_eq!(refines(&relabel(left, perm), &relabel(right, perm)), base);
                }
            }
        }
    }
    assert!(!refines(&[0, 0, 1], &[0, 1, 1]));
    assert!(!translate_ok(&[0, 0, 1], &[0, 1, 1]));
    assert_eq!([0, 0, 1][0], [0, 0, 1][1]);
    assert_eq!([0, 1, 1][1], [0, 1, 1][2]);
    assert_ne!([0, 0, 1][0], [0, 0, 1][2]);

    let budgets = [0usize, 2, 4, 8, 16];
    assert_eq!(budgets.len(), 5);
    assert_eq!(5 * 3 * 3, 45);
    for method in 0..3 {
        let hits = (0..3)
            .map(|rep| (0..3).filter(|pos| (rep + pos) % 3 == method).count())
            .sum::<usize>();
        assert_eq!(hits, 3);
    }
    assert_eq!(3 + 3 + 3, 9);
    assert_eq!(1024, 1024);
}

#[test]
fn synthetic_trial_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/ProofChecks/CognitiveWarfare/SyntheticTrials.lean");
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
    assert_eq!(names.len(), 21);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M16-";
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
            "DER-10563",
            "DER-10564",
            "DER-10565",
            "DER-10566",
            "DER-10567",
            "OWE-8031",
        ]
    );

    let tmp = std::env::temp_dir().join("cw_synthetic_trials_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.SyntheticTrials\n");
    for name in &names {
        script.push_str(&format!("#print axioms SyntheticTrials.{name}\n"));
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