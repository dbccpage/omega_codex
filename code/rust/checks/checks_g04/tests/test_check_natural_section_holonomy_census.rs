//! Tests for the natural-section holonomy census (port of
//! tests/test_check_natural_section_holonomy_census.py). FINITE_COMPUTATION on declared bounds.

use checks_g04::holonomy_census as nsh;
use checks_g04::pyjson::J;
use nsh::Perm;
use std::process::Command;

fn swap() -> Perm {
    Perm::new(&[1, 0])
}
fn ident() -> Perm {
    Perm::new(&[0, 1])
}

fn mismatch_names(r: &J) -> Vec<String> {
    r.at("mismatches").arr().iter().map(|m| m.at("name").as_str().unwrap().to_string()).collect()
}

// ---- controls

#[test]
fn control_path_with_swap_has_section_through_both_points() {
    let (nobj, edges) = nsh::graph("P3");
    let arrows = nsh::assignment_arrows(&edges, &[swap(), ident()]);
    assert_eq!(nsh::section_points_by_search(nobj, &arrows, 2), [0b11]);
    assert!(nsh::verify_section(&arrows, &[0, 1, 1]));
    let comp = &nsh::components(nobj, &arrows)[0];
    assert_eq!(nsh::holonomy(comp, &arrows, 2).fixed, [0, 1]);
}

#[test]
fn control_triangle_with_swap_has_no_section_and_group_order_two() {
    let (nobj, edges) = nsh::graph("triangle");
    let arrows = nsh::assignment_arrows(&edges, &[swap(), ident(), ident()]);
    assert_eq!(nsh::section_points_by_search(nobj, &arrows, 2), [0]);
    let comp = &nsh::components(nobj, &arrows)[0];
    let h = nsh::holonomy(comp, &arrows, 2);
    assert_eq!((h.group.len(), h.fixed.len()), (2, 0));
    assert!(!nsh::product_exists(nobj, &arrows, 2));
}

// ---- negative cases

#[test]
fn claimed_section_failing_one_arrow_is_refused() {
    let (_, edges) = nsh::graph("square");
    let arrows = nsh::assignment_arrows(&edges, &[ident(), ident(), ident(), swap()]);
    assert!(!nsh::verify_section(&arrows, &[0, 0, 0, 0]));
    assert!(nsh::verify_section(&nsh::assignment_arrows(&edges, &[ident(); 4]), &[0, 0, 0, 0]));
}

#[test]
fn arrowwise_criterion_disagrees_on_named_assignment() {
    let (nobj, edges) = nsh::graph("P2");
    let arrows = nsh::assignment_arrows(&edges, &[swap()]);
    assert_eq!(nsh::section_points_by_search(nobj, &arrows, 2)[0] & 1, 1);
    assert!(!nsh::arrowwise_wrong(&arrows, 0));
}

#[test]
fn parity_criterion_disagrees_on_square_k3() {
    let r = nsh::analyse_hop(4, &nsh::grid_graph(2, 2).1, 3, false);
    assert!(r.parity_clean);
    assert!(!r.section);
}

#[test]
fn negative_block_of_run_checks() {
    let res = nsh::run_checks(&nsh::expected());
    for f in ["claimed_section_refused", "arrowwise_disagrees", "parity_disagrees"] {
        assert_eq!(res.at("negative").at(f), &J::Bool(true), "{f}");
    }
}

// ---- counts

#[test]
fn ok_and_no_disagreements() {
    let res = nsh::run_checks(&nsh::expected());
    assert_eq!(res.at("ok"), &J::Bool(true), "{:?}", res.at("mismatches"));
    assert_eq!(res.at("disagreements_total"), &J::Int(0));
    assert_eq!(res.at("chain_failures"), &J::Int(0));
    assert_eq!(res.at("product_agreement").at("disagreements"), &J::Int(0));
}

#[test]
fn every_expected_part_a_count() {
    let res = nsh::run_checks(&nsh::expected());
    let expected = nsh::expected();
    assert_eq!(expected.at("part_a").items().len(), 24);
    for (key, want) in expected.at("part_a").items() {
        for (f, w) in want.items() {
            let got = res.at("part_a").at(key).get(f).cloned().unwrap_or(J::Int(0));
            assert_eq!(&got, w, "{key}.{f}");
        }
    }
}

#[test]
fn known_hand_counts() {
    let res = nsh::run_checks(&nsh::expected());
    let a = res.at("part_a");
    assert_eq!(a.at("square@k2").at("with_section"), &J::Int(8));
    assert_eq!(a.at("triangle@k3").at("without_section"), &J::Int(72));
    assert_eq!(a.at("P5@k3").at("assignments"), &J::Int(6 * 6 * 6 * 6));
}

#[test]
fn part_b_legacy_orders() {
    let res = nsh::run_checks(&nsh::expected());
    let b = res.at("part_b");
    let orders = |k: &str| b.at(k).at("orders").arr().iter().map(|x| x.as_i64().unwrap()).collect::<Vec<_>>();
    assert_eq!(orders("ladder_2x3@k3"), [6]);
    assert_eq!(orders("ladder_2x3@k4"), [24]);
    assert_eq!(orders("square_2x2@k3"), [3]);
    assert_eq!(orders("square_plus_edge@k4"), [1, 3, 2]);
    assert_eq!(b.at("star_K13@k2").at("section"), &J::Bool(false));
}

#[test]
fn ladder_odd_generators_depend_on_tree() {
    let res = nsh::run_checks(&nsh::expected());
    assert_eq!(res.at("odd_generators").at("ladder_2x3").arr()[3], J::Int(8));
    assert_eq!(res.at("odd_generators_other_tree").at("ladder_2x3"), &J::Int(10));
}

#[test]
fn uniform_flip() {
    let res = nsh::run_checks(&nsh::expected());
    let u = res.at("uniform_flip_section");
    for n in ["chain_P3", "chain_P4", "chain_P5", "chain_P6", "square_2x2"] {
        assert_eq!(u.at(n), &J::Bool(true), "{n}");
    }
    assert_eq!(u.at("triangle_C3"), &J::Bool(false));
}

// ---- mutations of the expected table are caught

fn mutated(path: &[&str], f: impl FnOnce(&mut J)) -> J {
    let mut m = nsh::expected();
    let mut cur = &mut m;
    for key in path {
        cur = cur.get_mut(key).expect("path exists in the expected table");
    }
    f(cur);
    nsh::run_checks(&m)
}

#[test]
fn mutated_part_a_count_is_caught() {
    let r = mutated(&["part_a", "square@k3", "without_section"], |x| *x = J::Int(x.as_i64().unwrap() + 1));
    assert_eq!(r.at("ok"), &J::Bool(false));
    assert!(mismatch_names(&r).iter().any(|n| n.contains("square@k3.without_section")));
}

#[test]
fn mutated_cost_is_caught() {
    let r = mutated(&["cost"], |x| *x = J::Int(x.as_i64().unwrap() + 1));
    assert_eq!(r.at("ok"), &J::Bool(false));
    assert!(mismatch_names(&r).iter().any(|n| n == "cost"));
}

#[test]
fn mutated_group_order_is_caught() {
    let r = mutated(&["part_b", "ladder_2x3@k4", "orders"], |x| *x = J::Arr(vec![J::Int(25)]));
    assert_eq!(r.at("ok"), &J::Bool(false));
    assert!(mismatch_names(&r).iter().any(|n| n == "part_b"));
}

#[test]
fn mutated_odd_generators_is_caught() {
    let r = mutated(&["odd_generators", "ladder_2x3"], |x| *x = J::Arr(vec![J::Int(15), J::Int(56), J::Int(15), J::Int(10)]));
    assert_eq!(r.at("ok"), &J::Bool(false));
    assert!(mismatch_names(&r).iter().any(|n| n == "odd_generators"));
}

#[test]
fn mutated_uniform_flip_is_caught() {
    let r = mutated(&["uniform_flip_section", "triangle_C3"], |x| *x = J::Bool(true));
    assert_eq!(r.at("ok"), &J::Bool(false));
    assert!(mismatch_names(&r).iter().any(|n| n == "uniform_flip_section"));
}

// ---- end to end

#[test]
fn main_prints_pass() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_natural_section_holonomy_census")).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0));
    assert!(text.contains("PASS"));
    assert!(text.contains("FINITE_COMPUTATION"));
}
