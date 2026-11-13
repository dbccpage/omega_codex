//! Unit tests and negative-control mutations for the One Way of Seeing seam.

use checks_g06::jobj;
use checks_g06::omega_codex_seam as ows;
use checks_g06::pyjson::J;

fn ints(v: &[i64]) -> J {
    J::from(v.to_vec())
}

fn pairs(v: &[(i64, i64)]) -> J {
    J::from(v.to_vec())
}

#[test]
fn counting_account_values() {
    let res = ows::check_counting_account().unwrap();
    assert_eq!(res["correlators"], ints(&[1, 1, 1, -1]));
    assert_eq!(res["chsh"], J::Int(4));
    assert_eq!(res["basis_defect"], J::Int(4));
    assert_eq!(res["unit_comparison_totals"], ints(&[2, 4]));
    assert_eq!(res["diag_comparison_totals"], ints(&[4, 4]));
}

#[test]
fn independence_one_way() {
    let res = ows::check_independence(20).unwrap();
    assert_eq!(res["grid_limit"], J::Int(20));
}

#[test]
fn certificates() {
    let res = ows::check_independence(5).unwrap();
    assert_eq!(res["e1_certificates"], pairs(&[(1, -1), (1, 0), (1, 1)]));
    assert_eq!(res["fminus_certificates"], pairs(&[(1, -1)]));
}

#[test]
fn bit_clause_tables() {
    let res = ows::check_bit_clause().unwrap();
    assert_eq!(res["pr_bit_lhs"], J::Int(8));
    assert_eq!(res["all_agree_bit_lhs"], J::Int(4));
}

#[test]
fn signed_permutations_exactly_eight() {
    let res = ows::check_signed_permutations(2).unwrap();
    assert_eq!(res["survivor_count"], J::Int(8));
    assert_eq!(res["survivors"].len(), 8);
}

#[test]
fn quartic_not_conserved_quadratic_conserved() {
    let res = ows::check_pair_scalars().unwrap();
    assert_eq!(res["quartic_before_num"], J::Int(1348));
    assert_eq!(res["quartic_after_num"], J::Int(2402));
    assert_eq!(res["denom"], J::Int(2500));
}

#[test]
fn conjugate_state() {
    let c1 = (-3, -8);
    let c2 = (12, -2);
    assert_eq!(ows::rt2_add(ows::g_quad(c1), ows::g_quad(c2)), (289, 0));
    assert_eq!(ows::rt2_add(ows::g_conj(c1), ows::g_conj(c2)), (289, 0));
    assert_ne!(ows::rt2_mul(ows::g_mid2((1, 1)), ows::g_mid2((1, 1))), ows::rt2_double(ows::g_mid2((3, 2))));
}

#[test]
fn conservation_grid() {
    let res = ows::check_conservation_grid().unwrap();
    assert_eq!(res["grid_pairs_checked"], J::Int(625));
}

#[test]
fn polarization_and_gram() {
    let res = ows::check_polarization().unwrap();
    assert_eq!(res["polarization_checked"], J::Bool(true));
}

#[test]
fn boundaries() {
    let res = ows::check_boundaries().unwrap();
    assert_eq!(res["indefinite_capacity_values"], ints(&[1, 1, 6, -2]));
}

#[test]
fn rt2_pos_strict_at_zero() {
    assert!(!ows::rt2_pos((0, 0)));
    assert!(ows::rt2_pos((1, 0)));
    assert!(ows::rt2_pos((0, 1)));
    assert!(ows::rt2_pos((-1, 1)));
    assert!(!ows::rt2_pos((1, -1)));
}

#[test]
fn q1_vs_h1_and_weight_separation_recurrence() {
    let res = ows::check_glossary_recurrence_controls().unwrap();
    assert_eq!(res["active_triangle_closure"], J::Int(1));
    assert_eq!(res["active_triangle_in_h1"], J::Bool(false));
    assert_eq!(res["zero_weight_active_residual"], J::Int(0));
    assert_eq!(res["positive_weight_active_residual"], J::Int(1));
}

#[test]
fn gauge_normalization_not_cost_preserving_and_readout_nonnegative() {
    let res = ows::check_glossary_recurrence_controls().unwrap();
    assert_eq!(res["gauge_shifted_costs"], ints(&[0, 2]));
    assert_eq!(res["signed_readout_weights"], pairs(&[(1, 2), (1, 2)]));
    assert_eq!(ows::counting_readout_weights((0, 0), (1, 1)), ((0, 0), (0, 0)));
}

#[test]
fn review_recurrence_controls() {
    let res = ows::check_review_recurrence_controls().unwrap();
    assert_eq!(res["gconj_multiplicative_pairs"], J::Int(625));
    assert_eq!(res["rational_chsh"], jobj! { "d" => 10, "bit_numerator" => 392, "s_numerator" => 28 });
    // Mutation: a nonlinear map passes reversibility, negation, and cost checks yet is
    // not additive, so the signed-permutation classification must require additivity.
    let u = (1, 0);
    let n = ows::nl_swap(u);
    assert_ne!(ows::nl_swap((u.0 + u.0, u.1 + u.1)), (2 * n.0, 2 * n.1));
}

#[test]
fn mutations_rejected() {
    // 1. Table entry changed (e = 2) fails nonnegativity at (a=1, b=-1)
    assert!(ows::prob4(2, 1, -1) < 0);
    // 2. Probe (2, 0) fails bound and reads e1 above its cost
    let bad_probe = (2, 0);
    assert!(ows::iabs(bad_probe.0) > 1);
    assert!(ows::pairing(bad_probe, (1, 0)) > ows::count_cost((1, 0)));
    // 3. Quartic readout fails conservation at (3, 4)
    let q_plus = ows::g_quad(ows::g_quad(ows::cmp_plus((3, 0), (4, 0))));
    let q_minus = ows::g_quad(ows::g_quad(ows::cmp_minus((3, 0), (4, 0))));
    assert_ne!(
        ows::rt2_add(q_plus, q_minus),
        ows::rt2_double(ows::rt2_double(ows::rt2_add(
            ows::g_quad(ows::g_quad((3, 0))),
            ows::g_quad(ows::g_quad((4, 0))),
        )))
    );
    // 4. Mixing map T(e1) = (1, 1) fails cost preservation
    assert_ne!(ows::count_cost((1, 1)), ows::count_cost((1, 0)));
    // 5. Conservation check with rt2_double applied once instead of twice fails
    let (x, y) = ((1, 0), (0, 1));
    let lhs = ows::rt2_add(ows::g_quad(ows::cmp_plus(x, y)), ows::g_quad(ows::cmp_minus(x, y)));
    let wrong_rhs = ows::rt2_double(ows::rt2_add(ows::g_quad(x), ows::g_quad(y)));
    assert_ne!(lhs, wrong_rhs);
}

#[test]
fn run_all_reports_ten_checks_in_order() {
    let report = ows::run_all().unwrap();
    let names: Vec<&str> = report.as_obj().unwrap().iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(names.len(), 10);
    assert_eq!(names[0], "S2_counting_account");
    assert_eq!(names[9], "review_recurrence_controls");
}
