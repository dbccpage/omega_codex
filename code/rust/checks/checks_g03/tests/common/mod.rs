//! Shared helpers of the DAG mutation tests.
#![allow(dead_code)]

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::textscan::contains_in_order;
use checks_g03::validate::{validate_dag_data, Options, Summary};

pub const DAG_REL: &str = "dag/derivation_dag.json";

pub fn canonical() -> J {
    J::parse(&Source::repo().read_text(DAG_REL).unwrap()).unwrap()
}

pub fn validate(data: &J) -> Result<Summary, String> {
    validate_dag_data(data, &Source::repo(), Options::default())
}

pub fn edge(from: &str, to: &str, kind: &str, note: &str) -> J {
    J::obj(vec![("from", J::s(from)), ("to", J::s(to)), ("kind", J::s(kind)), ("note", J::s(note))])
}

pub fn edges(data: &mut J) -> &mut Vec<J> {
    data.get_mut("edges").and_then(J::as_arr_mut).unwrap()
}

pub fn nodes(data: &mut J) -> &mut Vec<J> {
    data.get_mut("nodes").and_then(J::as_arr_mut).unwrap()
}

pub fn node<'a>(data: &'a mut J, id: &str) -> &'a mut J {
    nodes(data).iter_mut().find(|n| n.g("id").as_str() == Some(id)).unwrap()
}

pub fn node_by_code<'a>(data: &'a mut J, code: &str) -> &'a mut J {
    nodes(data).iter_mut().find(|n| n.g("code").as_str() == Some(code)).unwrap()
}

pub fn list<'a>(holder: &'a mut J, key: &str) -> &'a mut Vec<J> {
    holder.get_mut(key).and_then(J::as_arr_mut).unwrap()
}

/// Position of the edge `from -> to`.
pub fn edge_index(data: &J, from: &str, to: &str) -> usize {
    data.g("edges")
        .items()
        .iter()
        .position(|e| e.g("from").as_str() == Some(from) && e.g("to").as_str() == Some(to))
        .unwrap()
}

/// Removes the edge `from -> to` and returns its position and value.
pub fn pop_edge(data: &mut J, from: &str, to: &str) -> (usize, J) {
    let idx = edge_index(data, from, to);
    (idx, edges(data).remove(idx))
}

pub fn assert_canonical_counts(summary: &Summary) {
    assert!(summary.valid);
    assert_eq!(summary.total_nodes, 3347);
    assert_eq!(summary.total_edges, 7352);
    assert_eq!(summary.requires_admission_edges, 3486);
    let counts: Vec<(&str, usize)> = summary.bucket_counts.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    assert_eq!(counts, vec![("DERIVED", 726), ("IMAGINED", 10), ("OWED", 2611)]);
}

/// Baseline valid; the mutation is refused with a message that holds `expect` in order; the
/// revert restores validity and the canonical counts. Returns the reverted data.
pub fn break_and_recover<S>(
    mutate: impl FnOnce(&mut J) -> S,
    revert: impl FnOnce(&mut J, S),
    expect: &[&str],
) -> J {
    let mut data = canonical();
    assert!(validate(&data).unwrap().valid);
    let saved = mutate(&mut data);
    let err = validate(&data).expect_err("the mutated DAG was accepted");
    assert!(contains_in_order(&err, expect), "refused, but not as expected {expect:?}: {err}");
    revert(&mut data, saved);
    assert_canonical_counts(&validate(&data).unwrap());
    data
}

/// `break_and_recover` for a mutation that appends edges and a revert that pops them.
pub fn break_with_edges(new_edges: Vec<J>, expect: &[&str]) -> J {
    let n = new_edges.len();
    break_and_recover(
        |d| edges(d).extend(new_edges),
        |d, ()| {
            for _ in 0..n {
                edges(d).pop();
            }
        },
        expect,
    )
}
