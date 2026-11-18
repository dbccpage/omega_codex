//! Integration checks for Milestone 8 (`DER-12802`, `FibreSizeInvariance`)
//! and Milestone 9 (`DER-12910`, `PhiOneDichotomyFixtures`).

use omega_codex_kernels::spine::information::fibre_size_invariance::{
    collision_pairs, conjugate_readout, fibre_size, invert_permutation, max_fibre_size,
};
use omega_codex_kernels::spine::information::phi_one_dichotomy_fixtures::{
    brute_force_k4_integer_potential, check_k4_totally_unimodular_3x3,
    check_zero_gap_certificate, coboundary_residual, folded_non_unimodular_gap,
    k4_reduced_coboundary, l1_norm_rat, rat_i64,
};

#[test]
fn reversible_steps_preserve_report_fibres_while_merge_inflates_collisions() {
    let states: Vec<usize> = (0..8).collect();
    let vis: Vec<usize> = (0..4).collect();
    // 8 hidden states -> 4 visible boundary reports, each fibre of size 2
    let r = |x: usize| x / 2;
    assert_eq!(collision_pairs(&states, r), 4);
    assert_eq!(max_fibre_size(&states, &vis, r), 2);

    // Reversible hidden permutation pi and visible relabelling tau
    let pi = [3usize, 6, 0, 5, 1, 7, 2, 4];
    let tau = [2usize, 0, 3, 1];
    let pi_inv = invert_permutation(&pi).expect("pi is a bijection");
    let _tau_inv = invert_permutation(&tau).expect("tau is a bijection");

    let r_after = |x: usize| conjugate_readout(r, &pi_inv, &tau, x);
    for y in 0..4 {
        assert_eq!(
            fibre_size(&states, r_after, tau[y]),
            fibre_size(&states, r, y)
        );
    }
    assert_eq!(collision_pairs(&states, r_after), 4);
    assert_eq!(max_fibre_size(&states, &vis, r_after), 2);

    // Non-reversible hidden merge (all 8 states collapse to hidden state 0): collisions jump 4 -> 28!
    let r_merged = |_x: usize| r(0);
    assert_eq!(collision_pairs(&states, r_merged), 28);
    assert_eq!(max_fibre_size(&states, &vis, r_merged), 8);
}

#[test]
fn phi_one_dichotomy_k4_unimodularity_certificate_vs_search_and_folded_gap() {
    // 1. K_4 reduced coboundary matrix has all 20 3x3 minors in {-1, 0, +1}
    assert_eq!(check_k4_totally_unimodular_3x3(), (20, true));

    // 2. Certificate checking vs brute-force search on K_4:
    //    Take c = [1, -1, 0, 1, 0, 0] (pure cycle on triangle 0-1-2: pairs (0,1)=+1, (0,2)=-1, (1,2)=+1).
    //    Dual circulation w = [1, -1, 0, 1, 0, 0] satisfies B^T w == 0, ||w||_inf == 1, <w, c> == 3 == ||c||_1!
    let b_cols = k4_reduced_coboundary();
    let c_i64 = [1i64, -1, 0, 1, 0, 0];
    let c_rat: Vec<_> = c_i64.iter().copied().map(rat_i64).collect();
    let phi_opt = vec![rat_i64(0), rat_i64(0), rat_i64(0)];
    let w_dual = vec![
        rat_i64(1),
        rat_i64(-1),
        rat_i64(0),
        rat_i64(1),
        rat_i64(0),
        rat_i64(0),
    ];

    let (ok, cert_ops) = check_zero_gap_certificate(&c_rat, &b_cols, &phi_opt, &w_dual);
    assert!(ok);
    let (search_min, search_states) = brute_force_k4_integer_potential(&c_i64, 4);
    assert_eq!(
        search_min,
        l1_norm_rat(&coboundary_residual(&c_rat, &b_cols, &phi_opt))
    );
    assert_eq!(search_min, rat_i64(3));
    assert_eq!(search_states, 9 * 9 * 9); // 729 states vs linear 96 ops
    assert!(cert_ops < search_states);

    // Negative control: corrupted dual witness fails divergence-free check
    let mut w_bad = w_dual.clone();
    w_bad[0] = rat_i64(0);
    assert!(!check_zero_gap_certificate(&c_rat, &b_cols, &phi_opt, &w_bad).0);

    // 3. Non-unimodular folded basis [2, 0] has Q-optimum 1 < Z-optimum 2
    let (q_opt, z_opt) = folded_non_unimodular_gap(25);
    assert_eq!(q_opt, rat_i64(1));
    assert_eq!(z_opt, rat_i64(2));

    // Negative search bounds and overflowing 3x3 determinants panic cleanly.
    assert!(
        std::panic::catch_unwind(|| brute_force_k4_integer_potential(&[0; 6], i64::MIN)).is_err()
    );
    assert!(std::panic::catch_unwind(|| folded_non_unimodular_gap(-1)).is_err());
    assert!(std::panic::catch_unwind(|| {
        omega_codex_kernels::spine::information::phi_one_dichotomy_fixtures::det3_i64([
            [i64::MAX, 0, 0],
            [0, 2, 0],
            [0, 0, 1],
        ])
    })
    .is_err());
}
