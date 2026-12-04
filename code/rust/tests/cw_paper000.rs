//! Independent checks for the paper 000 finite-memory node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M01 node id leaves the allowed bands.

#[path = "cw_common/harness.rs"]
mod harness;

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


fn swap(x: (bool, bool), act: bool) -> (bool, bool) {
    if act { (x.1, x.0) } else { x }
}

fn admissible(x: (bool, bool)) -> bool {
    !(x.0 && x.1)
}

fn overwrite(_x: (bool, bool), a: (bool, bool)) -> (bool, bool) {
    a
}

fn gated(
    safe: fn((bool, bool)) -> bool,
    step: fn((bool, bool), (bool, bool)) -> (bool, bool),
    x: (bool, bool),
    a: (bool, bool),
) -> (bool, bool) {
    let next = step(x, a);
    if safe(next) { next } else { x }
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
    assert_eq!((false, false).0, (false, true).0);
    assert_ne!(swap((false, false), true).0, swap((false, true), true).0);
    assert_eq!(gated(admissible, overwrite, (false, false), (true, true)), (false, false));
}

#[test]
fn paper000_axioms_and_node_ids() {
    harness::check_module(
        "fm/lean/CognitiveWarfare/Paper000Relational.lean",
        "CognitiveWarfare.Paper000Relational",
        "Paper000Relational",
        55,
        "CW-M01-",
        &[
            "DER-10500", "DER-10501", "DER-10502", "DER-10503", "DER-10504", "DER-10505",
            "DER-10506", "DER-10507", "DER-10508", "OWE-8000", "OWE-8001", "OWE-8002",
        ],
    );
}

