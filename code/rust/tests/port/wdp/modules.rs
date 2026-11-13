//! Ports of the unit tests for swap_coherence, sameness_and_refinement,
//! rejection_and_compression, observer_completion, quantum_foundations,
//! discrete_gauge_and_topology, and genesis_and_sn.
use std::collections::{BTreeMap, BTreeSet};

use omega_codex_kernels::wdp::core_types::{rat, rint, GaussianRational, Matrix, Rat, RefusalCode};
use omega_codex_kernels::wdp::discrete_gauge_and_topology::*;
use omega_codex_kernels::wdp::genesis_and_sn::*;
use omega_codex_kernels::wdp::linalg::matmul;
use omega_codex_kernels::wdp::observer_completion::*;
use omega_codex_kernels::wdp::quantum_foundations::*;
use omega_codex_kernels::wdp::rejection_and_compression::*;
use omega_codex_kernels::wdp::sameness_and_refinement::*;
use omega_codex_kernels::wdp::swap_coherence::*;

use super::common::triangle;

fn line_system() -> StarShapedSwapSystem<i64> {
    StarShapedSwapSystem {
        center: 0,
        legal_pred: Box::new(|s| (-5..=5).contains(s)),
        adj_swap: Box::new(|s, i| s + i),
        inv_dist: Box::new(|s| s.unsigned_abs()),
        step_to_center: Box::new(|s| s - s.signum()),
    }
}

#[test]
fn star_shaped_loop_contraction() {
    let h = contract_swap_loop(&line_system(), &[-2, -1, 1, 2]).unwrap();
    assert_eq!(h[0], vec![-2, -1, 1, 2]);
    assert_eq!(h.last().unwrap(), &vec![0, 0, 0, 0]);
    assert!(h.len() <= 4);
    assert_eq!(contract_swap_loop(&line_system(), &[9]).unwrap_err().code, RefusalCode::InvalidInput);
    let stuck = StarShapedSwapSystem {
        step_to_center: Box::new(|s: &i64| *s),
        ..line_system()
    };
    assert_eq!(contract_swap_loop(&stuck, &[1]).unwrap_err().code, RefusalCode::BudgetExhausted);
}

#[test]
fn punctured_square_and_winding() {
    let o = punctured_square_obstruction().unwrap();
    assert_eq!(o.displacement_sum, (0, 0));
    assert_eq!(o.winding_number_around_center, 1);
    assert!(o.is_punctured_obstructed);
    // A center outside the loop, and the reversed loop.
    let pts: Vec<(Rat, Rat)> = [(0, 0), (1, 0), (1, 1), (0, 1)].iter().map(|&(x, y)| (rint(x), rint(y))).collect();
    assert_eq!(winding_number(&pts, &(rint(3), rint(3))).unwrap(), 0);
    let rev: Vec<_> = pts.iter().rev().cloned().collect();
    assert_eq!(winding_number(&rev, &(rat(1, 2), rat(1, 2))).unwrap(), -1);
    // A triangle around the center, traversed twice.
    let tri: Vec<(Rat, Rat)> = [(2, 0), (-1, 2), (-1, -2), (2, 0), (-1, 2), (-1, -2)]
        .iter()
        .map(|&(x, y)| (rint(x), rint(y)))
        .collect();
    assert_eq!(winding_number(&tri, &(rint(0), rint(0))).unwrap(), 2);
}

#[test]
fn guarded_3cube_paths_coherence() {
    let c = guarded_3cube_paths();
    assert!(c.all_paths_commute);
    assert_eq!(c.paths.len(), 6);
    assert_eq!(c.terminal_state, Some((1, 1, 1)));
}

#[test]
fn failed_sameness_not_interchangeable() {
    let eq = |a: &i64, b: &i64| a == b;
    let carrier = [0, 1, 2];
    assert!(!is_interchangeable(eq, &0, &1, &carrier));
    assert!(is_interchangeable(eq, &0, &0, &carrier));
    let p = verify_failed_sameness_properties(eq, &0, &1, &carrier).unwrap();
    assert!(p.failed_predicate && p.not_interchangeable && p.distinct_presentations && p.symmetric_no_order);
    assert!(verify_failed_sameness_properties(eq, &0, &0, &carrier).is_err());
    let asym = |x: &i64, y: &i64| match (*x, *y) {
        (0, 1) => false,
        (1, 0) => true,
        _ => x == y,
    };
    let p = verify_failed_sameness_properties(asym, &0, &1, &carrier).unwrap();
    assert!(p.failed_predicate && p.not_interchangeable && p.distinct_presentations);
    assert!(!p.symmetric_no_order);

    // Without reflexivity, a failed comparison can leave both profiles identical.
    let always_false = |_: &i64, _: &i64| false;
    let p = verify_failed_sameness_properties(always_false, &0, &1, &carrier).unwrap();
    assert!(p.failed_predicate && p.distinct_presentations && !p.not_interchangeable);
    let p = verify_failed_sameness_properties(always_false, &0, &0, &carrier).unwrap();
    assert!(p.failed_predicate && !p.distinct_presentations && !p.not_interchangeable);
}

#[test]
fn cohomological_excess() {
    let table: BTreeMap<(&str, &str), i64> =
        [(("A", "A"), 0), (("A", "B"), 3), (("B", "A"), 1), (("B", "C"), 2), (("C", "A"), 4)]
            .into_iter()
            .collect();
    let e = |x: &&str, y: &&str| rint(*table.get(&(*x, *y)).unwrap_or(&0));
    assert_eq!(loop_excess(e, &"A"), rint(0));
    assert_eq!(two_way_excess(e, &"A", &"B"), rint(4));
    assert_eq!(triangle_circulation(e, &"A", &"B", &"C"), rint(9));
    assert_eq!(antisymmetrized_excess(e, &"A", &"B"), rint(2));
    let e2 = |x: &&str, y: &&str| if (*x, *y) == ("u", "v") { rint(5) } else { rint(2) };
    let g = |x: &&str| if *x == "u" { rint(10) } else { rint(3) };
    assert!(verify_raising_maps_to_coboundary(e2, g, &"u", &"v"));
}

#[test]
fn nine_element_bijection() {
    let bij: BTreeMap<String, String> = (0..9).map(|i| (format!("e{i}"), format!("e{}", (i + 1) % 9))).collect();
    assert!(verify_9element_carrier_bijection(&bij));
    let small: BTreeMap<String, String> = (0..8).map(|i| (format!("e{i}"), format!("e{i}"))).collect();
    assert!(!verify_9element_carrier_bijection(&small));
    let non_inj: BTreeMap<String, String> = (0..9).map(|i| (format!("e{i}"), "e0".to_owned())).collect();
    assert!(!verify_9element_carrier_bijection(&non_inj));
}

fn task(acc: &[&str], rej: &[&str]) -> RejectionTask {
    RejectionTask {
        accepted: acc.iter().map(|s| (*s).to_owned()).collect(),
        rejected: rej.iter().map(|s| (*s).to_owned()).collect(),
    }
}

#[test]
fn rejection_rule_reuse() {
    let t1 = task(&["a", "b"], &["x", "y"]);
    let r = evaluate_rejection_rule_reuse(&t1, &t1.clone());
    assert!(r.is_sound && r.is_complete && !r.is_trapped);
    let r = evaluate_rejection_rule_reuse(&t1, &task(&["a", "x"], &["b", "y"]));
    assert!(!r.is_sound && r.is_trapped);
    assert_eq!(r.false_rejections, vec!["x".to_owned()]);
    assert_eq!(r.missed_rejections, vec!["b".to_owned()]);
}

#[test]
fn clipped_counts_and_collision() {
    assert_eq!(reconstruct_clipped_signed_counts(&[1, 1, 1, -1, -1], 2).unwrap(), vec![1, 2, 2, 1, 0]);
    assert!(reconstruct_clipped_signed_counts(&[1], -1).is_err());
    let c = detect_sharp_horizon_collision(2).unwrap();
    assert_eq!(c.collision_horizon, 5);
    assert!(c.caps_collide && c.distinct_counts && c.sharp_collision_confirmed);
    assert!(detect_sharp_horizon_collision(0).is_err());
    assert!(detect_sharp_horizon_collision(i64::MAX).is_err());
}

#[test]
fn stuttered_process() {
    let r = verify_stuttered_process_not_state_minimal().unwrap();
    assert_eq!(r.minimal_trace, "ABABABAB");
    assert_eq!(r.stuttered_trace, "AABAABAABAAB");
    assert!(r.destuttered_traces_agree);
    assert_eq!((r.minimal_quotient_states, r.stuttered_quotient_states), (2, 3));
    assert!(r.stuttered_needs_more_states);
}

fn m(rows: &[&[i64]]) -> Matrix {
    rows.iter().map(|r| r.iter().map(|&x| rint(x)).collect()).collect()
}

#[test]
fn sharp_completion_dims() {
    let r = sharp_observer_completion_dim(&m(&[&[1, 0, 0], &[0, 1, 0]]), &m(&[&[0, 1, 0], &[0, 0, 1]]), &m(&[&[1, 0, 0]])).unwrap();
    assert_eq!((r.dim_r_inter_b1, r.dim_r_inter_b1_inter_ker_o0, r.completion_dim), (1, 1, 0));
    let r = sharp_observer_completion_dim(&m(&[&[1, 1, 0]]), &m(&[&[1, 1, 0]]), &m(&[&[1, 0, 0]])).unwrap();
    assert_eq!((r.dim_r_inter_b1, r.dim_r_inter_b1_inter_ker_o0, r.completion_dim), (1, 0, 1));
}

#[test]
fn sharp_completion_with_dependent_rows() {
    // R and B1 with repeated rows: R ∩ B1 = span(e1) still has dimension 1.
    let rr = m(&[&[0, 1, 0], &[0, 2, 0], &[1, 0, 0]]);
    let bb = m(&[&[0, 1, 0], &[0, 3, 0], &[0, 0, 1]]);
    let r = sharp_observer_completion_dim(&rr, &bb, &m(&[&[0, 1, 0]])).unwrap();
    assert_eq!((r.dim_r_inter_b1, r.dim_r_inter_b1_inter_ker_o0, r.completion_dim), (1, 0, 1));
    let r = sharp_observer_completion_dim(&rr, &bb, &[]).unwrap();
    assert_eq!(r.dim_r_inter_b1_inter_ker_o0, 1);
    assert!(sharp_observer_completion_dim(&m(&[&[1, 0]]), &m(&[&[1, 0, 0]]), &[]).is_err());
}

#[test]
fn fiber_constancy_and_trace_loss() {
    let s = |p: &[(&str, &str)]| -> BTreeMap<String, String> { p.iter().map(|(a, b)| ((*a).into(), (*b).into())).collect() };
    let rm = s(&[("s1", "repA"), ("s2", "repA"), ("s3", "repB")]);
    assert!(is_fiber_constant(&rm, &s(&[("s1", "d0"), ("s2", "d0"), ("s3", "d1")])));
    assert!(!is_fiber_constant(&rm, &s(&[("s1", "d0"), ("s2", "d1"), ("s3", "d1")])));
    let w = multiset_vs_final_state_loss_witness();
    assert!(w.multiset_loses_final_state && w.final_state_loses_counts);
}

#[test]
fn born_nonselection_and_readout() {
    let r = verify_born_nonselection().unwrap();
    assert!(r.standard_repeatable && r.deformed_nonselection);
    assert_eq!(r.p_deformed_half, rat(3, 4));
    let p0 = m(&[&[1, 0], &[0, 0]]);
    assert!(born_affine_readout(&p0, &p0, &rat(3, 2)).is_err());
    assert!(born_affine_readout(&p0, &m(&[&[1]]), &rint(1)).is_err());
}

#[test]
fn hadamard_pythagorean_and_complex_structures() {
    for (a, b) in [(1, 1), (5, 7), (10, 14), (12, 17)] {
        assert!(verify_2adic_hadamard_obstruction(a, b));
    }
    assert!(!verify_2adic_hadamard_obstruction(0, 5));
    let u = pythagorean_phase_unit().unwrap();
    assert_eq!((u.re.clone(), u.im.clone()), (rat(3, 5), rat(4, 5)));
    for n in 1..10 {
        assert_eq!(pythagorean_power_mod5(n).unwrap(), (3, 4));
    }
    assert!(pythagorean_power_mod5(0).is_err());
    let (jp, jn) = orthogonal_complex_structures_q2();
    let minus_i = m(&[&[-1, 0], &[0, -1]]);
    assert_eq!(matmul(&jp, &jp), minus_i);
    assert_eq!(matmul(&jn, &jn), minus_i);
    let jt: Matrix = (0..2).map(|i| (0..2).map(|j| jp[j][i].clone()).collect()).collect();
    assert_eq!(matmul(&jt, &jp), m(&[&[1, 0], &[0, 1]]));
    let rep = verify_replica_l1_vs_l2sq_additivity();
    assert!(rep.l1_disjoint_additive && rep.l2sq_disjoint_additive && rep.l1_degree_one_homogeneous && rep.l2sq_fails_degree_one);
}

#[test]
fn thickened_affine_verdicts() {
    let (c0, c1, e) = (rint(0), rint(1), rat(1, 4));
    assert_eq!(classify_thickened_affine(&c0, &c1, &e, &rat(1, 5)).unwrap(), ThickenedVerdict::Decide0);
    assert_eq!(classify_thickened_affine(&c0, &c1, &e, &rint(0)).unwrap(), ThickenedVerdict::Decide0);
    assert_eq!(classify_thickened_affine(&c0, &c1, &e, &rat(4, 5)).unwrap(), ThickenedVerdict::Decide1);
    assert_eq!(classify_thickened_affine(&c0, &c1, &e, &rint(1)).unwrap(), ThickenedVerdict::Decide1);
    assert_eq!(classify_thickened_affine(&c0, &c1, &rat(3, 5), &rat(1, 2)).unwrap(), ThickenedVerdict::AbstainNoRule);
    assert!(classify_thickened_affine(&c1, &c0, &e, &c0).is_err());
    assert!(classify_thickened_affine(&c0, &c1, &rint(-1), &c0).is_err());
}

#[test]
fn syndromes_gauge_and_lggr() {
    assert_eq!(meron_plaquette_syndrome_recovery(&[0, 1, 1, 0]), vec![1]);
    assert!(meron_plaquette_syndrome_recovery(&[0, 0, 0, 0]).is_empty());
    assert!(meron_plaquette_syndrome_recovery(&[1, 0, 1, 0]).is_empty());
    assert_eq!(meron_plaquette_syndrome_recovery(&[0, -1, 3, 0]), vec![1]);
    assert_eq!(toric_star_syndrome_sum(&[1, 0, 1, 0]), 0);
    assert_eq!(toric_star_syndrome_sum(&[1, 1, 1, 1]), 0);
    assert_eq!(toric_star_syndrome_sum(&[1, 0, 0, 0]), 1);
    let t = triangle();
    assert_eq!(
        edge_sign_gauge_transport(&t, &[rint(1), rint(2), rint(3)], &[1, -1, 1]).unwrap(),
        vec![rint(1), rint(-2), rint(3)]
    );
    assert!(edge_sign_gauge_transport(&t, &[rint(1), rint(2), rint(3)], &[1, 2, 1]).is_err());
    assert!(lggr_quotient_verdict(&rint(0), &rint(0)));
    assert!(!lggr_quotient_verdict(&rint(1), &rint(0)));
    assert!(!lggr_quotient_verdict(&rint(0), &rint(1)));
}

fn set(xs: &[&str]) -> BTreeSet<String> {
    xs.iter().map(|s| (*s).to_owned()).collect()
}

#[test]
fn demand_accounting_and_profiles() {
    for (n, c) in [(0, 0), (1, 0), (2, 1), (3, 3), (4, 6)] {
        assert_eq!(all_pairs_count(n).unwrap(), c);
    }
    assert!(all_pairs_count(-1).is_err());
    let s = demand_step(&set(&["p1", "p2"]), &set(&["p1", "p9"]), &set(&["p3"]));
    assert_eq!((s.s, s.d, s.b, s.s_next), (2, 1, 1, 2));
    assert_eq!(s.nxt, set(&["p2", "p3"]));
    let w = verify_identity_is_index_not_profile();
    assert!(w.distinct_indices && w.profiles_coincide && w.identity_separated_from_profile);
}

#[test]
fn realification_and_difference_laws() {
    let one = GaussianRational::one();
    let zero = GaussianRational::zero();
    let r4 = realify_2x2(&[[one.clone(), zero.clone()], [zero.clone(), one]]);
    assert_eq!((0..4).fold(rint(0), |a, i| a + &r4[i][i]), rint(4));
    let a = [[GaussianRational::from_ints(1, 2), GaussianRational::from_ints(0, -1)], [GaussianRational::from_ints(3, 0), GaussianRational::from_ints(-1, 1)]];
    let b = [[GaussianRational::from_ints(2, -1), GaussianRational::from_ints(1, 1)], [GaussianRational::from_ints(0, 4), GaussianRational::from_ints(1, 0)]];
    let mut ab = [[GaussianRational::zero(), GaussianRational::zero()], [GaussianRational::zero(), GaussianRational::zero()]];
    for i in 0..2 {
        for j in 0..2 {
            for k in 0..2 {
                ab[i][j] = &ab[i][j] + &(&a[i][k] * &b[k][j]);
            }
        }
    }
    // Realification is multiplicative.
    assert_eq!(matmul(&realify_2x2(&a), &realify_2x2(&b)), realify_2x2(&ab));
    assert!(verify_primitive_difference_laws(&PRIMITIVE_DIFFERENCE_SAMPLE).all_laws_hold);
    assert!(verify_torsor_and_operations(&TORSOR_SAMPLE).torsor_verified);
    let mir = verify_mirror_non_identification();
    assert!(mir.non_identified && mir.two_torsion_obstruction);
    let ze = verify_zero_equivalence_quotient(&ZERO_EQUIVALENCE_SAMPLE);
    assert!(ze.reflexive_ok && ze.symmetric_ok);
    assert_eq!(ze.distinct_quotient_classes, 2);
}
