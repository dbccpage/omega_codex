//! Tests for the Slice 6 independent finite models (ProfilePreorderAndGenerator).

use checks_g06::jobj;
use checks_g06::profile_preorder as models;
use checks_g06::pyjson::J;

fn rel(rows: &[&[bool]]) -> models::Rel {
    rows.iter().map(|r| r.to_vec()).collect()
}

fn pairs(p: &[(i64, i64)]) -> J {
    J::from(p.to_vec())
}

#[test]
fn profile_preorder_hierarchy_on_two_and_three_elements() {
    let res2 = models::check_profile_preorder_hierarchy(2).unwrap();
    assert_eq!(res2["total_relations"], J::Int(16));
    assert_eq!(res2["preorder_count"], J::Int(4));
    assert_eq!(res2["equivalence_count"], J::Int(2));

    let res3 = models::check_profile_preorder_hierarchy(3).unwrap();
    assert_eq!(res3["total_relations"], J::Int(512));
    assert_eq!(res3["preorder_count"], J::Int(29));
    assert_eq!(res3["equivalence_count"], J::Int(5));
    assert!(res3["non_preorder_profile_differs_count"].as_i128().unwrap() > 0);
}

#[test]
fn d2_and_bool_leq_boundary_cases() {
    let d2 = rel(&[&[false, true], &[false, false]]);
    assert!(!models::is_preorder(&d2));
    assert_eq!(models::mutual_comp(&d2), rel(&[&[false, false], &[false, false]]));
    assert_eq!(models::profile_equiv(&d2), rel(&[&[true, false], &[false, true]]));

    let bool_leq = rel(&[&[true, true], &[false, true]]);
    assert!(models::is_preorder(&bool_leq));
    assert!(!models::is_equivalence(&bool_leq));
    assert_eq!(models::profile_equiv(&bool_leq), models::mutual_comp(&bool_leq));
    assert_eq!(models::mutual_comp(&bool_leq), rel(&[&[true, false], &[false, true]]));
}

#[test]
fn ten_stick_reflection_and_burnside_orbits() {
    let res = models::check_ten_stick_reflection().unwrap();
    assert_eq!(res["total_configs"], J::Int(1024));
    assert_eq!(res["palindromes"], J::Int(32));
    assert_eq!(res["non_palindromic_mirror_configs"], J::Int(992));
    assert_eq!(res["reflection_orbits"], J::Int(528));
    assert_eq!(res["stick_left_right_raw"], J::Int(2));
    assert_eq!(res["stick_left_right_residual"], J::Int(0));
    assert_eq!(res["stick_left_mid_raw"], J::Int(2));
    assert_eq!(res["stick_left_mid_residual"], J::Int(2));
}

#[test]
fn four_step_lift_and_trivial_lift() {
    let res = models::check_four_step_lift().unwrap();
    assert_eq!(res["lifted_carrier_size"], J::Int(4));
    assert_eq!(res["two_sheet_holonomy_census"], models::check_two_sheet_holonomy_census().unwrap());
}

#[test]
fn two_sheet_holonomy_census_across_all_16_intertwining_maps() {
    let res = models::check_two_sheet_holonomy_census().unwrap();
    assert_eq!(res["total_intertwining_maps"], J::Int(16));
    assert_eq!(res["period_two_count"], J::Int(2));
    assert_eq!(res["period_four_count"], J::Int(2));
    assert_eq!(res["four_step_return_count"], J::Int(4));
    assert_eq!(res["pointwise_non_return_witness_count"], J::Int(12));
    assert_eq!(res["mixed_non_bijective_count"], J::Int(12));
}

#[test]
fn stick_carrier_threshold_n1_n2_n3() {
    let res = models::check_stick_carrier_threshold().unwrap();
    assert_eq!(res["minimal_threshold_n"], J::Int(3));
    let by_n = &res["by_n"];
    assert_eq!(by_n["1"]["all_residual_eq_hamming"], J::Bool(true));
    assert_eq!(by_n["1"]["has_single_stick_mirror_collapse"], J::Bool(false));
    assert_eq!(by_n["1"]["has_positive_single_stick_residual"], J::Bool(false));

    assert_eq!(by_n["2"]["all_residual_eq_hamming"], J::Bool(false));
    assert_eq!(by_n["2"]["has_single_stick_mirror_collapse"], J::Bool(true));
    assert_eq!(by_n["2"]["mirror_collapse_pairs"], pairs(&[(0, 1)]));
    assert_eq!(by_n["2"]["has_positive_single_stick_residual"], J::Bool(false));
    assert_eq!(by_n["2"]["max_single_stick_residual"], J::Int(0));

    assert_eq!(by_n["3"]["all_residual_eq_hamming"], J::Bool(false));
    assert_eq!(by_n["3"]["has_single_stick_mirror_collapse"], J::Bool(true));
    assert_eq!(by_n["3"]["mirror_collapse_pairs"], pairs(&[(0, 2)]));
    assert_eq!(by_n["3"]["has_positive_single_stick_residual"], J::Bool(true));
    assert_eq!(by_n["3"]["positive_residual_pairs"], pairs(&[(0, 1), (1, 2)]));
    assert_eq!(by_n["3"]["max_single_stick_residual"], J::Int(2));

    let hi: [(&str, &[(i64, i64)]); 2] =
        [("4", &[(0, 3), (1, 2)]), ("10", &[(0, 9), (1, 8), (2, 7), (3, 6), (4, 5)])];
    for (n_hi, expected_mirror) in hi {
        assert_eq!(by_n[n_hi]["all_residual_eq_hamming"], J::Bool(false));
        assert_eq!(by_n[n_hi]["has_single_stick_mirror_collapse"], J::Bool(true));
        assert_eq!(by_n[n_hi]["mirror_collapse_pairs"], pairs(expected_mirror));
        assert_eq!(by_n[n_hi]["has_positive_single_stick_residual"], J::Bool(true));
        assert_eq!(by_n[n_hi]["max_single_stick_residual"], J::Int(2));
    }
}

#[test]
fn reflective_generator_and_depth_d_thresholds() {
    let res = models::check_reflective_generator_and_depth_d().unwrap();
    assert_eq!(res["one_token_bridge_carrier_size"], J::Int(2));
    assert_eq!(res["one_token_bridge_rel_size"], J::Int(1));
    assert_eq!(
        res["depth1_obstruction_counts"],
        jobj! {"1" => 0, "2" => 0, "3" => 1, "4" => 3, "5" => 6, "6" => 10, "7" => 15, "8" => 21}
    );
    assert_eq!(res["radius_d_thresholds"], jobj! {"0" => 3, "1" => 5, "2" => 7, "3" => 9, "4" => 11});
}

#[test]
fn multi_round_capacity_and_adaptive_horizon() {
    let res = models::check_multi_round_capacity_and_adaptive_horizon().unwrap();
    assert_eq!(res["max_separated_n_by_d"], jobj! {"0" => 2, "1" => 4, "2" => 6, "3" => 8, "4" => 10});
    for n in 0..17i128 {
        let r = res["adaptive_radii"][n.to_string().as_str()].as_i128().unwrap();
        assert_eq!(r, n / 2);
        assert!(n <= 2 * r + 2);
    }
    assert_ne!(models::graph_profile_d(6, 3, 2), models::graph_profile_d(6, 4, 2));
    assert_eq!(models::graph_profile_d(7, 3, 2), (None, None));
    assert_eq!(models::graph_profile_d(7, 4, 2), (None, None));

    let pigeon = &res["pigeonhole_capacity_checks"];
    assert_eq!(pigeon["1"], jobj! {"histories" => 2, "injective_at_2k_minus_1" => 0, "injective_at_2k" => 2});
    assert_eq!(pigeon["2"], jobj! {"histories" => 4, "injective_at_2k_minus_1" => 0, "injective_at_2k" => 24});
}
