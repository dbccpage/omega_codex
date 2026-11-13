//! Tests for the probe-acquisition census (former tests/test_check_probe_acquisition_census.py).
//! FINITE_COMPUTATION, n <= 6.

use checks_g07::check_probe_acquisition_census as m;
use std::sync::OnceLock;

fn result() -> &'static m::Report {
    static R: OnceLock<m::Report> = OnceLock::new();
    R.get_or_init(|| m::run_checks(&m::expected()))
}

#[test]
fn control_n3() {
    let ps = m::partitions(3);
    let allp: Vec<usize> = (0..ps.len()).collect();
    assert_eq!(ps.len(), 5);
    assert!(ps.iter().all(|p| m::acquires(3, &allp, &m::complete_table(3, p))));
    assert_eq!(m::value_masks(3, &allp).0, 3);
    assert_eq!(m::value_transcripts(3, &allp).0, 3);
}

#[test]
fn negative_cases_all_refused() {
    for (name, ok) in m::negative_cases() {
        assert!(ok, "{name}");
    }
}

#[test]
fn short_table_leaves_two() {
    let (missing, _tr, cons) = m::short_table_case(3);
    assert_eq!(missing, (1, 2));
    assert_eq!(cons.len(), 2);
}

#[test]
fn counts_equal_expected() {
    let r = result();
    let e = m::expected();
    assert!(r.ok, "{:?}", r.mismatches);
    assert_eq!(r.census.unpromised, e.unpromised);
    assert_eq!(r.census.exactly, e.exactly);
    assert_eq!(r.census.at_most, e.at_most);
    assert!(r.census.path2_disagreements.is_empty());
}

#[test]
fn half_square() {
    for n in 1..7i64 {
        assert_eq!(result().census.unpromised[&n.to_string()], n * (n - 1) / 2);
    }
}

#[test]
fn diagonal_zero_vs_promised() {
    for n in 2..7usize {
        assert_eq!(result().census.exactly[&format!("{n},{n}")], 0);
        assert!(m::promised_count(n, n) > 0);
    }
}

#[test]
fn main_prints_pass() {
    let (text, code) = m::run_main();
    assert_eq!(code, 0);
    assert!(text.contains("PASS"));
    assert!(text.contains("FINITE_COMPUTATION"));
}

#[test]
fn mutation() {
    for (tab, key) in [("unpromised", "4"), ("exactly", "5,3"), ("at_most", "6,4")] {
        let mut e = m::expected();
        let t = match tab {
            "unpromised" => &mut e.unpromised,
            "exactly" => &mut e.exactly,
            _ => &mut e.at_most,
        };
        *t.get_mut(key).unwrap() += 1;
        let r = m::run_checks(&e);
        assert!(!r.ok);
        assert!(r.mismatches.iter().any(|x| x.count == format!("{tab}[{key}]")));
    }
    for key in ["cost", "cost_path2", "at_most_cells_equal_promised"] {
        let mut e = m::expected();
        match key {
            "cost" => e.cost += 1,
            "cost_path2" => e.cost_path2 += 1,
            _ => e.at_most_cells_equal_promised += 1,
        }
        let r = m::run_checks(&e);
        assert!(!r.ok);
        assert!(r.mismatches.iter().any(|x| x.count == key));
    }
}
