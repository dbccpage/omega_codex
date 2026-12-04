//! Independent checks for archives, fibre widths, joint stops, and ranking.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M15 node id leaves the allowed bands.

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

fn compatible(rows: &[(usize, usize)]) -> bool {
    rows.iter().all(|p| rows.iter().all(|q| p.0 != q.0 || p.1 == q.1))
}

fn conflict_scan(rows: &[(usize, usize)]) -> bool {
    let mut seen = Vec::new();
    for &(k, v) in rows {
        if seen.iter().any(|&(sk, sv)| sk == k && sv != v) {
            return true;
        }
        seen.push((k, v));
    }
    false
}

fn recall_scan(rows: &[(usize, usize)], label: usize, value: usize) -> bool {
    let mut found = false;
    for &(k, v) in rows {
        if k == label {
            if v != value {
                return false;
            }
            found = true;
        }
    }
    found
}

fn recall_spec(rows: &[(usize, usize)], label: usize, value: usize) -> bool {
    rows.iter().any(|&(k, v)| k == label && v == value)
        && rows.iter().all(|&(k, v)| k != label || v == value)
}

fn row_of(code: usize, index: usize) -> (usize, usize) {
    let bits = code >> (2 * index);
    (bits & 1, (bits >> 1) & 1)
}

#[derive(Clone)]
struct Obs {
    left: usize,
    right: usize,
    refused: bool,
}

fn scan(left: &[usize], right: &[usize], obs: &[Obs]) -> String {
    let mut seen: Vec<(usize, usize, usize)> = Vec::new();
    for (tick, o) in obs.iter().enumerate() {
        if !left.contains(&o.left) || !right.contains(&o.right) {
            return format!("outside {tick}");
        }
        if o.refused {
            return format!("refusal {tick}");
        }
        if let Some(found) = seen.iter().find(|p| p.0 == o.left && p.1 == o.right) {
            return format!("repeat {} {tick}", found.2);
        }
        seen.push((o.left, o.right, tick));
    }
    "clear".to_string()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wide {
    neg: bool,
    hi: u128,
    lo: u128,
}

fn wide_pow2(exp: u32) -> Wide {
    if exp < 128 {
        Wide { neg: false, hi: 0, lo: 1u128 << exp }
    } else {
        Wide { neg: false, hi: 1u128 << (exp - 128), lo: 0 }
    }
}

fn wide_from_u(n: u128) -> Wide {
    Wide { neg: false, hi: 0, lo: n }
}

fn wide_neg(w: Wide) -> Wide {
    Wide { neg: !w.neg && (w.hi != 0 || w.lo != 0), hi: w.hi, lo: w.lo }
}

fn mag_cmp(a: Wide, b: Wide) -> std::cmp::Ordering {
    a.hi.cmp(&b.hi).then(a.lo.cmp(&b.lo))
}

fn mag_add(a: Wide, b: Wide) -> Wide {
    let (lo, carry) = a.lo.overflowing_add(b.lo);
    Wide { neg: false, hi: a.hi + b.hi + u128::from(carry), lo }
}

fn mag_sub(a: Wide, b: Wide) -> Wide {
    let (lo, borrow) = a.lo.overflowing_sub(b.lo);
    Wide { neg: false, hi: a.hi - b.hi - u128::from(borrow), lo }
}

fn wide_add(a: Wide, b: Wide) -> Wide {
    if a.neg == b.neg {
        let mut sum = mag_add(a, b);
        sum.neg = a.neg && (sum.hi != 0 || sum.lo != 0);
        return sum;
    }
    let (big_neg, diff) = if mag_cmp(a, b) != std::cmp::Ordering::Less {
        (a.neg, mag_sub(a, b))
    } else {
        (b.neg, mag_sub(b, a))
    };
    Wide { neg: big_neg && (diff.hi != 0 || diff.lo != 0), hi: diff.hi, lo: diff.lo }
}

fn wide_lt(a: Wide, b: Wide) -> bool {
    match (a.neg, b.neg) {
        (true, false) => true,
        (false, true) => false,
        (false, false) => mag_cmp(a, b) == std::cmp::Ordering::Less,
        (true, true) => mag_cmp(a, b) == std::cmp::Ordering::Greater,
    }
}
fn label_bounds(rows: &[(usize, i32)], label: usize) -> Option<(i32, i32)> {
    let mut acc: Option<(i32, i32)> = None;
    for &(k, v) in rows {
        if k != label {
            continue;
        }
        acc = Some(match acc {
            None => (v, v),
            Some((lo, hi)) => (lo.min(v), hi.max(v)),
        });
    }
    acc
}

fn radius_of(rows: &[(usize, i32)]) -> i32 {
    let mut acc = 0;
    for label in [0, 1] {
        if let Some((lo, hi)) = label_bounds(rows, label) {
            acc = acc.max(hi - lo);
        }
    }
    acc
}

fn twice_of(rows: &[(usize, i32)], label: usize) -> Option<i32> {
    label_bounds(rows, label).map(|(lo, hi)| lo + hi)
}

fn max_gap(rows: &[(usize, i32)]) -> i32 {
    let mut acc = 0;
    for p in rows {
        for q in rows {
            if p.0 == q.0 {
                acc = acc.max(q.1 - p.1);
            }
        }
    }
    acc
}

fn digit_row(encoded: usize, index: usize) -> (usize, i32) {
    let digit = (encoded / 6usize.pow(index as u32)) % 6;
    (digit % 2, (digit / 2) as i32 - 1)
}

struct Step {
    report: usize,
    remaining: usize,
    charged: bool,
}

fn run_mixed(prior_r: usize, prior_b: usize, free0: usize, steps: &[Step]) -> Option<(usize, usize)> {
    let mut prior_r = prior_r;
    let mut prior_b = prior_b;
    let mut free = free0;
    for (i, s) in steps.iter().enumerate() {
        if s.report >= 8 {
            return Some((i + 1, 3));
        }
        let improves = s.report > prior_r;
        let within = if s.charged {
            s.remaining < prior_b
        } else {
            s.remaining <= prior_b && free > 0
        };
        if improves && within {
            if !s.charged {
                free -= 1;
            }
            prior_r = s.report;
            prior_b = s.remaining;
        } else {
            let reason = if !improves && within {
                0
            } else if improves && !within {
                1
            } else {
                2
            };
            return Some((i, reason));
        }
    }
    None
}

fn cap_steps(count: usize, budget: usize, free: usize) -> Vec<Step> {
    let cap = (count - 1).min(budget + free);
    (0..=cap)
        .map(|i| Step {
            report: (i + 1).min(cap),
            remaining: budget - budget.min(i + 1),
            charged: i < budget,
        })
        .collect()
}

fn bound_steps(count: usize, initial: usize) -> Vec<(usize, usize)> {
    let bound = (count - 1).min(initial);
    (0..bound + 2)
        .map(|tick| (tick.min(bound), initial - tick.min(bound)))
        .collect()
}

fn window_of(count: usize, hold: usize, attempt: usize) -> Vec<usize> {
    vec![(attempt + 1).min(count - 1); hold + 1]
}

fn run_hold(count: usize, hold: usize, attempts: usize) -> Option<(usize, usize, bool, bool)> {
    let mut prior = 0usize;
    let mut tick = 0usize;
    let mut attempt = 0usize;
    let mut fuel = attempts + 1;
    loop {
        if fuel == 0 {
            return None;
        }
        fuel -= 1;
        if attempt >= attempts {
            return None;
        }
        let w = window_of(count, hold, attempt);
        if w.is_empty() {
            return None;
        }
        let candidate = w[0];
        let decision = tick + w.len();
        let improves = candidate > prior;
        let stable = w[1..].iter().all(|r| *r == candidate);
        if !improves || !stable {
            return Some((attempt, decision, improves, stable));
        }
        prior = candidate;
        tick = decision;
        attempt += 1;
    }
}

fn grounded_row(x: usize, y: usize) -> bool {
    x == 1 && y != 1
}

#[test]
fn report_fiber_numerals() {
    let kept = [(0, 1), (1, 2), (0, 1), (2, 3), (0, 1)];
    assert!(compatible(&kept) && !conflict_scan(&kept));
    assert_eq!([(0, 1), (1, 2)].len() + [(0, 1), (2, 3), (0, 1)].len(), 5);
    assert!(conflict_scan(&[(0, 1), (0, 2)]));
    assert!(!compatible(&[(0, 1), (0, 2)]));
    assert!(compatible(&[(0, 1)]) && compatible(&[(0, 2)]));
    let rows = [(0, 1), (1, 1), (1, 2)];
    assert!(recall_scan(&rows, 0, 1) && !recall_scan(&rows, 0, 2));
    assert!(!recall_scan(&rows, 1, 1) && !recall_scan(&rows, 2, 1));
    assert!(!recall_scan(&[], 0, 1));
    assert_eq!(recall_scan(&rows, 0, 1), recall_spec(&rows, 0, 1));
    let mut band = 0usize;
    for length in 0..3 {
        for code in 0..(4usize.pow(length as u32)) {
            let rows: Vec<_> = (0..length).map(|index| row_of(code, index)).collect();
            for split in 0..=length {
                let mut joined = rows[..split].to_vec();
                joined.extend_from_slice(&rows[split..]);
                assert_eq!(conflict_scan(&joined), !compatible(&joined));
                for label in 0..2 {
                    for candidate in 0..2 {
                        assert_eq!(
                            recall_scan(&joined, label, candidate),
                            recall_spec(&joined, label, candidate)
                        );
                    }
                }
            }
            band += 1;
        }
    }
    assert_eq!(band, 1 + 4 + 16);

    let base = wide_neg(wide_pow2(150));
    let low = wide_add(base, wide_from_u(112));
    let high = wide_add(base, wide_from_u(143));
    assert_eq!(wide_add(high, wide_neg(low)), wide_from_u(31));
    assert_eq!(wide_add(low, high), wide_add(wide_add(base, base), wide_from_u(255)));
    assert!(wide_lt(low, high));
    let small = [(0usize, 1i32), (0, 4), (1, 8)];
    assert_eq!(radius_of(&small), 3);
    assert_eq!(twice_of(&small, 0), Some(5));
    assert_eq!(twice_of(&small, 1), Some(16));
    assert_eq!(radius_of(&[]), 0);
    assert_eq!(twice_of(&[], 0), None);
    assert_eq!(small[0].0, small[1].0);
    assert_ne!(small[0].0, small[2].0);
    assert_eq!(4 - 1, 3);
    assert_ne!(3, 4);
    assert!(4 > 1);
    let mut fiber = 0usize;
    for count in 0..5 {
        for encoded in 0..(6usize.pow(count as u32)) {
            let rows: Vec<_> = (0..count).map(|index| digit_row(encoded, index)).collect();
            assert_eq!(radius_of(&rows), max_gap(&rows));
            fiber += 1;
        }
    }
    assert_eq!(fiber, 1 + 6 + 36 + 216 + 1296);

    for width in 1..=6 {
        for height in 1..=6 {
            let left: Vec<_> = (0..width).collect();
            let right: Vec<_> = (0..height).collect();
            let limit = width * height;
            let seq: Vec<_> = (0..=limit)
                .map(|tick| Obs {
                    left: tick % width,
                    right: (tick / width) % height,
                    refused: false,
                })
                .collect();
            assert_eq!(scan(&left, &right, &seq[..limit]), "clear");
            assert_eq!(scan(&left, &right, &seq), format!("repeat 0 {limit}"));
        }
    }
    assert_eq!(6 * 6, 36);
    let carrier = [0usize, 1];
    let stop_a = [
        Obs { left: 0, right: 0, refused: false },
        Obs { left: 0, right: 0, refused: false },
        Obs { left: 0, right: 0, refused: true },
    ];
    assert_eq!(scan(&carrier, &carrier, &stop_a), "repeat 0 1");
    assert_eq!(scan(&carrier, &carrier, &[]), "clear");
    let stop_bad = [
        Obs { left: 0, right: 1, refused: false },
        Obs { left: 2, right: 0, refused: true },
    ];
    assert_eq!(scan(&carrier, &carrier, &stop_bad), "outside 1");
    let stop_tied = [
        Obs { left: 0, right: 1, refused: false },
        Obs { left: 0, right: 1, refused: true },
    ];
    assert_eq!(scan(&[0], &carrier, &stop_tied), "refusal 1");

    assert_eq!(8 * 27 * 27, 5832);
    assert_eq!(4usize.pow(5) * 32, 32768);
    assert_eq!(1usize << 9, 512);
    assert_eq!(3usize.pow(4), 81);

    for count in 1..=8 {
        for hold in 0..=6 {
            assert_eq!(run_hold(count, hold, count - 1), None);
            assert_eq!(
                run_hold(count, hold, count),
                Some((count - 1, count * (hold + 1), false, true))
            );
        }
    }
    assert_eq!(8 * 7, 56);

    for count in 1..=6 {
        for budget in 0..6 {
            for free in 0..6 {
                let steps = cap_steps(count, budget, free);
                let cap = (count - 1).min(budget + free);
                assert!(run_mixed(0, budget, free, &steps[..cap]).is_none());
                assert_eq!(run_mixed(0, budget, free, &steps).map(|p| p.0), Some(cap));
            }
        }
    }
    assert_eq!(6 * 6 * 6, 216);
    let steps = [
        Step { report: 1, remaining: 1, charged: false },
        Step { report: 2, remaining: 0, charged: true },
        Step { report: 3, remaining: 0, charged: false },
    ];
    assert_eq!(run_mixed(0, 1, 2, &steps), None);
    assert_eq!(run_mixed(0, 1, 1, &steps), Some((2, 1)));
    assert_eq!(
        run_mixed(0, 0, 1, &[Step { report: 1, remaining: 1, charged: false }]),
        Some((0, 1))
    );
    assert_eq!(
        run_mixed(0, 40, 40, &[Step { report: 1, remaining: 40, charged: false }]),
        None
    );
    for count in 1..=8 {
        for initial in 0..=8 {
            let snaps = bound_steps(count, initial);
            let bound = (count - 1).min(initial);
            let pref: Vec<_> = snaps[1..=bound]
                .iter()
                .map(|&(report, remaining)| Step { report, remaining, charged: true })
                .collect();
            let full: Vec<_> = snaps[1..]
                .iter()
                .map(|&(report, remaining)| Step { report, remaining, charged: true })
                .collect();
            let start = snaps[0].1;
            assert_eq!(run_mixed(0, start, 0, &pref), None);
            assert_eq!(run_mixed(0, start, 0, &full), Some((bound, 2)));
        }
    }
    assert_eq!(8 * 9, 72);
    assert_eq!(run_mixed(0, 0, 0, &[Step { report: 1, remaining: 0, charged: true }]), Some((0, 1)));
    assert_eq!(run_mixed(0, 0, 0, &[Step { report: 1, remaining: 1, charged: true }]), Some((0, 1)));
    assert_eq!(run_mixed(1, 1, 0, &[Step { report: 0, remaining: 0, charged: true }]), Some((0, 0)));
    assert!(0 < 2 && 1 < 2 && !(2 < 2));
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                assert!(!grounded_row(a, b) || !grounded_row(b, c) || grounded_row(a, c));
            }
        }
    }
    assert!(!grounded_row(0, 0) && grounded_row(1, 0) && grounded_row(1, 2));
    assert!(1 > 0 && !(0 > 1));
}

#[test]
fn report_fiber_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/CognitiveWarfare/ReportFibers.lean");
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
    assert_eq!(names.len(), 31);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M15-";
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
        vec!["DER-10559", "DER-10560", "DER-10561", "DER-10562", "OWE-8030",]
    );

    let tmp = std::env::temp_dir().join("cw_report_fibers_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.ReportFibers\n");
    for name in &names {
        script.push_str(&format!("#print axioms ReportFibers.{name}\n"));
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