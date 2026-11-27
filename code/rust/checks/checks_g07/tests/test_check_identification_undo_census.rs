//! Tests for the identification-undo census (former
//! tests/test_check_identification_undo_census.py). The census is computed once and the
//! expectation mutations are compared against that one computation.

use checks_g07::check_identification_undo_census as m;
use std::collections::BTreeMap;
use std::sync::OnceLock;

fn census() -> &'static BTreeMap<String, i64> {
    static C: OnceLock<BTreeMap<String, i64>> = OnceLock::new();
    C.get_or_init(|| m::census(m::MAX_TERMS, m::MAX_ASSERTIONS))
}

fn result() -> m::Report {
    m::check_census(census(), &m::expected(), 0.0)
}

#[test]
fn control() {
    assert!(m::controls().iter().all(|(_, ok)| *ok));
    assert_eq!(m::do_identify(&m::two_empty(), 0, 1), m::one_term());
}

#[test]
fn negative_cases_refused() {
    let neg = m::negatives();
    assert!(!neg.is_empty());
    assert!(neg.iter().all(|(_, ok)| *ok), "{neg:?}");
}

#[test]
fn wrong_criterion_named_instance() {
    let g = m::one_bare();
    assert!(m::undone_by_search(&g, 0, 1, &mut m::Counters::default()));
    assert!(!m::wrong_both_bare(&g, 0, 1));
}

#[test]
fn bad_restoration_refused() {
    let claim = m::State::new(2, vec![(0, 0, 0)]);
    assert!(m::find_witness(&m::two_between(), &claim).is_none());
}

#[test]
fn counts_match_expected() {
    let r = result();
    assert!(r.ok, "{:?}", r.mismatches);
    for (key, want) in m::EXPECTED {
        assert_eq!(r.counts[key], want, "{key}");
    }
}

#[test]
fn no_disagreements_and_exclusive() {
    let r = result();
    let c = &r.counts;
    for key in [
        "disagreements",
        "not_exclusive",
        "not_covered",
        "argument_order_differences",
        "relation_exchange_differences",
        "exact_undo_without_bare",
        "additions_not_nothing_left",
        "removals_not_clearable",
    ] {
        assert_eq!(c[key], 0, "{key}");
    }
    assert_eq!(c["relation_exchange_instances"], c["instances"]);
    assert_eq!(c["undone"] + c["not_undone"], c["instances"]);
    assert_eq!(c["clearable"] + c["uncleared"] + c["nothing_left"], c["instances"]);
}

#[test]
fn exchange_relations() {
    let g = m::State::new(2, vec![(0, 0, 1), (1, 1, 1)]);
    assert_eq!(m::exchange_relations(&g), m::State::new(2, vec![(0, 1, 1), (1, 0, 1)]));
    assert_eq!(m::exchange_relations(&m::exchange_relations(&g)), g);
}

#[test]
fn main_output() {
    let (text, code) = m::render(&result());
    assert_eq!(code, 0);
    assert!(text.contains("PASS"));
    assert!(text.contains("FINITE_COMPUTATION"));
}

#[test]
fn mutation() {
    for key in ["undone", "argument_order_differences", "relation_exchange_instances", "renamings_tried"] {
        let mut mutated = m::expected();
        *mutated.get_mut(key).unwrap() += 1;
        let r = m::check_census(census(), &mutated, 0.0);
        assert!(!r.ok);
        assert!(r.mismatch_on(key));
    }
}
