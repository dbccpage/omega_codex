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

// Compare direct reachability on (object, permutation) states with the
// generator closure. Each record below is an actual permutation.
fn transport_closure(base: usize, arrows: &[nsh::Arrow], size: usize) -> std::collections::HashSet<(usize, Perm)> {
    use std::collections::HashSet;
    let start = (base, Perm::id(size));
    let mut reached = HashSet::from([start]);
    let mut todo = vec![start];
    while let Some((node, map)) = todo.pop() {
        for &(a, b, arrow) in arrows {
            if node == a {
                let next = (b, arrow.after(&map));
                if reached.insert(next) {
                    todo.push(next);
                }
            }
            if node == b {
                let next = (a, arrow.inv().after(&map));
                if reached.insert(next) {
                    todo.push(next);
                }
            }
        }
    }
    reached
}

#[test]
fn related_families_preserve_closed_walks_and_unique_component_extensions() {
    let permutations = nsh::all_perms(3);
    let absent = permutations.len();
    let choices = absent + 1;
    let endpoints = [(0, 1), (0, 2), (1, 2), (1, 2)];
    for mut code in 0..choices.pow(endpoints.len() as u32) {
        let mut arrows = Vec::new();
        for (a, b) in endpoints {
            let choice = code % choices;
            code /= choices;
            if choice != absent {
                arrows.push((a, b, permutations[choice]));
            }
        }
        for component in nsh::components(4, &arrows) {
            let inside: Vec<_> = arrows.iter().copied()
                .filter(|(x, _, _)| component.contains(x))
                .collect();
            for &base in &component {
                let order: Vec<_> = std::iter::once(base)
                    .chain(component.iter().copied().filter(|&v| v != base))
                    .collect();
                let loop_group = nsh::holonomy(&order, &arrows, 3);
                let reachable = transport_closure(base, &arrows, 3);
                let direct: std::collections::HashSet<_> = reachable
                    .iter()
                    .filter_map(|&(v, p)| (v == base).then_some(p))
                    .collect();
                assert_eq!(loop_group.group, direct, "at {base}, with {arrows:?}");

                let closed: Vec<_> = reachable.iter().map(|&(v, p)| (base, v, p)).collect();
                assert_eq!(transport_closure(base, &closed, 3), reachable);
                for point in 0..3u8 {
                    let mut extensions = 0;
                    for state in 0..3usize.pow(4) {
                        let [a, b, c, d] = [1, 3, 9, 27].map(|place| ((state / place) % 3) as u8);
                        let values = [a, b, c, d];
                        if values[base] != point {
                            continue;
                        }
                        let natural = nsh::verify_section(&inside, &values);
                        assert_eq!(natural, nsh::verify_section(&closed, &values));
                        extensions += usize::from(natural);
                    }
                    // Free choices at objects outside this component were enumerated too.
                    let outside = 3usize.pow((4 - component.len()) as u32);
                    assert_eq!(extensions, outside * usize::from(loop_group.fixed.contains(&point)));
                }
            }
        }
    }
}

#[test]
fn related_family_descent_checks_the_readout_map() {
    // Two independent involutions. The second flips two unused readouts.
    let carrier_swap = swap();
    let readout_swap = Perm::new(&[0, 1, 3, 2]);
    let record = |i: usize| {
        let carrier = if i & 1 == 0 { ident() } else { carrier_swap };
        let readout = if i & 2 == 0 { Perm::id(4) } else { readout_swap };
        (carrier, readout)
    };
    for i in 0..4 {
        let (c, r) = record(i);
        assert_eq!((c.inv(), r.inv()), (c, r));
        for j in 0..4 {
            let (d, s) = record(j);
            assert_eq!((d.after(&c), s.after(&r)), record(i ^ j));
        }
    }

    // Three pairs of equal and unequal interpretations, with two ways of
    // spelling each record. Test every subset of the declared equations.
    let words = [0usize, 1, 2, 3, 1, 0, 2, 3];
    let equations = [(0, 5), (1, 4), (2, 6), (0, 1), (0, 2), (1, 7)];
    for mask in 0..(1 << equations.len()) {
        let declared: Vec<_> = equations.iter().enumerate().filter_map(|(bit, &(a, b))| {
            (mask & (1 << bit) != 0).then_some((words[a], words[b]))
        }).collect();
        let mut equal = [[false; 4]; 4];
        for (i, row) in equal.iter_mut().enumerate() {
            row[i] = true;
        }
        for &(a, b) in &declared {
            for offset in 0..4 {
                equal[a ^ offset][b ^ offset] = true;
                equal[b ^ offset][a ^ offset] = true;
            }
        }
        for via in 0..4 {
            for i in 0..4 {
                for j in 0..4 {
                    equal[i][j] |= equal[i][via] && equal[via][j];
                }
            }
        }
        let descends = (0..4).all(|a| (0..4).all(|b| !equal[a][b] || record(a) == record(b)));
        assert_eq!(descends, declared.iter().all(|&(a, b)| record(a) == record(b)));
    }

    // The pair transport misses the equation's failure on the unused readouts.
    assert_eq!(record(0).0, record(2).0);
    assert_ne!(record(0), record(2));
}

#[test]
fn heterogeneous_crossings_and_unconstrained_local_root_values() {
    // Bool and Fin 2 use distinct vertex types and retain the same two admissible pairs.
    let plain = [(0, 1, ident())];
    let flipped = [(0, 1, ident()), (0, 1, swap())];
    assert_eq!(nsh::section_points_by_search(2, &plain, 2), [0b11]);
    assert_eq!(nsh::section_points_by_search(2, &flipped, 2), [0]);
    assert!(nsh::holonomy(&[0, 1], &flipped, 2).fixed.is_empty());

    // Each Boolean alternative permits only its own connecting sign. Both
    // endpoints have the same local loop-fixed candidates in the two families.
    for (negated, arrow) in [(false, ident()), (true, swap())] {
        let arrows = [(0, 1, arrow)];
        for base in 0..2 {
            assert_eq!(transport_closure(base, &arrows, 2).iter()
                .filter(|(v, _)| *v == base).count(), 1);
        }
        for a in 0..2 {
            for b in 0..2 {
                assert_eq!(nsh::verify_section(&arrows, &[a, b]), (a != b) == negated);
            }
        }
    }
}
