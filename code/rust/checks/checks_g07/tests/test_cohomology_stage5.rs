//! Finite checks for Stage 5 (`DER-14500`, `DER-14501`, `DER-14502`, `DER-14503`),
//! Rust module `omega_codex_kernels::spine::information::cohomology_stage5`.
//!
//! Scope: exact integer graph cohomology (`H^0`, `H^1`, spanning-forest chord
//! cycle bases, and potential reconstruction), `Z/2` Cech context-cover ranks and
//! dual parity witnesses, the three-instance `LocalGlobalSystem` schema (`OWE-33`
//! closure invariance vs `OWE-28` `WLEM` Kripke price), and simplicial cochain
//! complexes up to degree 6 with exact `i128` Bareiss and Smith Normal Form ranks,
//! typed [`Refused`] paths, and zero floats.

use omega_codex_kernels::spine::information::cohomology_stage5::{
    alt_sign_i128, analyze_graph_cohomology, analyze_simplicial_cohomology, analyze_z2_cech,
    audit_contextuality_instance, audit_report_closure_instance, bareiss_rank_i128,
    check_h0_cocycle_and_component_constancy, checked_mat_mul_i128, ck_abs_i128, ck_add,
    ck_add_i128, ck_add_i64, ck_div, ck_div_i128, ck_i128_from_i64, ck_i128_from_usize, ck_mul,
    ck_mul_i128, ck_mul_i64, ck_neg_i128, ck_neg_i64, ck_rem, ck_rem_i128, ck_shl_usize,
    ck_shr_usize, ck_sub, ck_sub_i128, ck_sub_i64, ck_u32, ck_u8_from_usize, ck_usize_from_i128,
    ck_usize_from_u8, cochain1_from_chord_class, count_local_context_sections, delete_slot,
    eval_h1_chord_class, eval_walk_tally, graph_coboundary0, graph_fixture_chain,
    graph_fixture_cube_skeleton, graph_fixture_disconnected_4_3, graph_fixture_disconnected_5_5,
    graph_fixture_petersen, graph_fixture_reunion, graph_fixture_tetrahedron_skeleton,
    graph_fixture_two_comp_lean, replay_local_global_obstruction_schema,
    smith_invariant_factors_i128, solve_exact_potential,
    solve_z2_target, verify_all_even_odd_contexts_obstruction, verify_chord_basis_decomposition,
    verify_delete_slot_comm, verify_der55_and_der206_adapters, verify_solid_simplex_cone_homotopy,
    z2_dot, z2_fixture_four_context_even_control, z2_fixture_ghz, z2_fixture_mermin_peres,
    z2_fixture_specker_triangle, z2_fixture_three_context_path_control, DirectedGraph, GraphLink,
    LocalGlobalDomain, Refused, SimplicialComplex, Z2CechSystem, Z2TargetDecision,
    MAX_CECH_CTXS, MAX_CECH_VARS, MAX_GRAPH_LINKS, MAX_GRAPH_PLACES, MAX_SIMPLICIAL_DIM,
    MAX_SIMPLICIAL_VERTICES,
};

#[test]
fn der14500_graph_cohomology_betti_ranks_chord_classes_and_potentials() {
    // 1. `reunion`: n=3, m=3, c=1, b0=1, b1=1, class [38], non-exact.
    let reunion = graph_fixture_reunion().expect("reunion graph");
    let reunion_an = analyze_graph_cohomology(&reunion).expect("reunion analysis");
    assert_eq!(reunion_an.num_places, 3);
    assert_eq!(reunion_an.num_links, 3);
    assert_eq!(reunion_an.comp_count, 1);
    assert_eq!(reunion_an.uf_comp_count, 1);
    assert_eq!(reunion_an.b0, 1);
    assert_eq!(reunion_an.rank_d0, 2);
    assert_eq!(reunion_an.b1, 1);
    assert_eq!(reunion_an.forest_links, vec![0, 1]);
    assert_eq!(reunion_an.chord_links, vec![2]);
    assert_eq!(reunion_an.euler_poincare_lhs, 0);
    assert_eq!(reunion_an.euler_poincare_rhs, 0);

    let reunion_w = reunion.default_cochain1().expect("reunion w");
    assert_eq!(
        eval_h1_chord_class(&reunion, &reunion_an, &reunion_w),
        Ok(vec![38])
    );
    assert_eq!(
        solve_exact_potential(&reunion, &reunion_an, &reunion_w),
        Err(Refused::NonExactCochain {
            chord_index: 0,
            chord_link: 2,
            cycle_tally: 38,
        })
    );
    let (reunion_phi, reunion_cls) =
        verify_chord_basis_decomposition(&reunion, &reunion_an, &reunion_w)
            .expect("reunion decomp");
    assert_eq!(reunion_phi, vec![0, 1, 2]);
    assert_eq!(reunion_cls, vec![38]);

    // 2. `chain`: n=3, m=2, c=1, b0=1, b1=0, exact.
    let chain = graph_fixture_chain().expect("chain graph");
    let chain_an = analyze_graph_cohomology(&chain).expect("chain analysis");
    assert_eq!(
        (
            chain_an.num_places,
            chain_an.num_links,
            chain_an.comp_count,
            chain_an.b0,
            chain_an.rank_d0,
            chain_an.b1,
        ),
        (3, 2, 1, 1, 2, 0)
    );
    let chain_w = chain.default_cochain1().expect("chain w");
    assert_eq!(
        eval_h1_chord_class(&chain, &chain_an, &chain_w),
        Ok(Vec::<i128>::new())
    );
    assert_eq!(
        solve_exact_potential(&chain, &chain_an, &chain_w),
        Ok(vec![0, 1, 2])
    );

    // 3. `tetrahedron_skeleton` (K_4): n=4, m=6, c=1, b0=1, b1=3.
    let tet = graph_fixture_tetrahedron_skeleton().expect("tetrahedron skeleton");
    let tet_an = analyze_graph_cohomology(&tet).expect("tet analysis");
    assert_eq!(
        (
            tet_an.num_places,
            tet_an.num_links,
            tet_an.comp_count,
            tet_an.b0,
            tet_an.rank_d0,
            tet_an.b1,
        ),
        (4, 6, 1, 1, 3, 3)
    );
    assert_eq!(tet_an.forest_links, vec![0, 1, 2]);
    assert_eq!(tet_an.chord_links, vec![3, 4, 5]);
    let tet_w = tet.default_cochain1().expect("tet w");
    let tet_cls = eval_h1_chord_class(&tet, &tet_an, &tet_w).expect("tet class");
    assert_eq!(tet_cls, vec![1, 1, 2]);
    assert!(matches!(
        solve_exact_potential(&tet, &tet_an, &tet_w),
        Err(Refused::NonExactCochain {
            chord_index: 0,
            chord_link: 3,
            cycle_tally: 1
        })
    ));
    let tet_exact = graph_coboundary0(&tet, &[10, 23, 7, 41]).expect("tet d0");
    assert_eq!(
        eval_h1_chord_class(&tet, &tet_an, &tet_exact),
        Ok(vec![0, 0, 0])
    );
    assert_eq!(
        solve_exact_potential(&tet, &tet_an, &tet_exact),
        Ok(vec![0, 13, -3, 31])
    );

    // 4. `cube_skeleton` (Q_3): n=8, m=12, c=1, b0=1, b1=5.
    let cube = graph_fixture_cube_skeleton().expect("cube skeleton");
    let cube_an = analyze_graph_cohomology(&cube).expect("cube analysis");
    assert_eq!(
        (
            cube_an.num_places,
            cube_an.num_links,
            cube_an.comp_count,
            cube_an.b0,
            cube_an.rank_d0,
            cube_an.b1,
        ),
        (8, 12, 1, 1, 7, 5)
    );
    assert_eq!(cube_an.euler_poincare_lhs, -4);
    assert_eq!(cube_an.euler_poincare_rhs, -4);
    let cube_w = cube.default_cochain1().expect("cube w");
    let (_, cube_cls) =
        verify_chord_basis_decomposition(&cube, &cube_an, &cube_w).expect("cube decomp");
    assert_eq!(cube_cls.len(), 5);
    assert!(cube_cls.iter().any(|&c| c != 0));
    // Two-sided chord-basis roundtrip on an arbitrary Z^5 target vector.
    let sample_z5 = vec![-7_i128, 0, 19, -4, 42];
    let rep_z5 = cochain1_from_chord_class(&cube_an, &sample_z5).expect("rep z5");
    assert_eq!(
        eval_h1_chord_class(&cube, &cube_an, &rep_z5),
        Ok(sample_z5)
    );

    // 5. Disconnected 2-component graph: n=5, m=5, c=2, b0=2, b1=2.
    let disc = graph_fixture_disconnected_5_5().expect("disconnected 5,5");
    let disc_an = analyze_graph_cohomology(&disc).expect("disc analysis");
    assert_eq!(
        (
            disc_an.num_places,
            disc_an.num_links,
            disc_an.comp_count,
            disc_an.uf_comp_count,
            disc_an.b0,
            disc_an.rank_d0,
            disc_an.b1,
        ),
        (5, 5, 2, 2, 2, 3, 2)
    );
    assert_eq!(disc_an.comp_roots, vec![0, 3]);
    assert_eq!(disc_an.root_of_place, vec![0, 0, 0, 3, 3]);
    let disc_w = disc.default_cochain1().expect("disc w");
    assert_eq!(
        eval_h1_chord_class(&disc, &disc_an, &disc_w),
        Ok(vec![7, 11])
    );
    assert_eq!(
        check_h0_cocycle_and_component_constancy(&disc, &disc_an, &[5, 5, 5, -9, -9]),
        Ok((true, true))
    );
    assert_eq!(
        check_h0_cocycle_and_component_constancy(&disc, &disc_an, &[5, 5, 6, -9, -9]),
        Ok((false, false))
    );
    assert_eq!(
        solve_exact_potential(&disc, &disc_an, &[2, 3, 5, 4, 4]),
        Ok(vec![0, 2, 5, 0, 4])
    );

    // 6. Lean `twoCompGraph` exact mirror (n=4, m=3, c=2, b0=2, b1=1, chord [7]),
    //    isolated-place variant (n=4, m=3, c=2, b0=2, b1=1, chord [38]), and Petersen (n=10, m=15, c=1, b0=1, b1=6).
    let twocomp = graph_fixture_two_comp_lean().expect("twoCompGraph");
    let twocomp_an = analyze_graph_cohomology(&twocomp).expect("twoCompGraph an");
    assert_eq!(
        (twocomp_an.b0, twocomp_an.rank_d0, twocomp_an.b1, twocomp_an.comp_roots.as_slice()),
        (2, 2, 1, &[0, 2][..])
    );
    assert_eq!(
        eval_h1_chord_class(
            &twocomp,
            &twocomp_an,
            &twocomp.default_cochain1().expect("twocomp w")
        ),
        Ok(vec![7])
    );

    let disc43 = graph_fixture_disconnected_4_3().expect("disc 4,3");
    let disc43_an = analyze_graph_cohomology(&disc43).expect("disc 4,3 an");
    assert_eq!(
        (disc43_an.b0, disc43_an.rank_d0, disc43_an.b1),
        (2, 2, 1)
    );
    assert_eq!(
        eval_h1_chord_class(
            &disc43,
            &disc43_an,
            &disc43.default_cochain1().expect("w43")
        ),
        Ok(vec![38])
    );

    let pet = graph_fixture_petersen().expect("petersen");
    let pet_an = analyze_graph_cohomology(&pet).expect("petersen an");
    assert_eq!(
        (pet_an.num_places, pet_an.num_links, pet_an.b0, pet_an.rank_d0, pet_an.b1),
        (10, 15, 1, 9, 6)
    );
    let _ = verify_chord_basis_decomposition(&pet, &pet_an, &pet.default_cochain1().expect("pw"))
        .expect("petersen decomp");
}

#[test]
fn der14501_z2_cech_contextuality_ranks_dual_certificates_and_controls() {
    // 1. Mermin-Peres (9 vars, 6 contexts, rank = 5, dim ker = 4, dim H^1 = 1).
    let (mp_sys, mp_target, mp_even) = z2_fixture_mermin_peres().expect("mp fixture");
    assert!(mp_sys.all_even_degrees);
    assert_eq!(mp_sys.var_degrees, vec![2; 9]);
    let mp_rk = analyze_z2_cech(&mp_sys).expect("mp rank");
    assert_eq!(
        (mp_rk.num_vars, mp_rk.num_ctxs, mp_rk.rank_d0, mp_rk.dim_ker_d0, mp_rk.dim_im_d0, mp_rk.dim_h1),
        (9, 6, 5, 4, 5, 1)
    );
    assert_eq!(
        count_local_context_sections(&mp_sys, &mp_target),
        Ok(vec![4, 4, 4, 4, 4, 4])
    );
    match solve_z2_target(&mp_sys, &mp_rk, &mp_target).expect("mp solve") {
        Z2TargetDecision::Obstructed {
            dual_certificate,
            cohomology_coords,
        } => {
            assert_eq!(dual_certificate, vec![1, 1, 1, 1, 1, 1]);
            assert_eq!(cohomology_coords, vec![1]);
            assert_eq!(mp_sys.eval_d0_transpose(&dual_certificate), Ok(vec![0; 9]));
            assert_eq!(z2_dot(&dual_certificate, &mp_target), Ok(1));
        }
        other => panic!("expected Obstructed on Mermin-Peres, got {other:?}"),
    }
    match solve_z2_target(&mp_sys, &mp_rk, &mp_even).expect("mp even control") {
        Z2TargetDecision::Exact {
            global_witness,
            cohomology_coords,
        } => {
            assert_eq!(cohomology_coords, vec![0]);
            assert_eq!(mp_sys.eval_d0(&global_witness), Ok(mp_even));
        }
        other => panic!("expected Exact on Mermin-Peres even control, got {other:?}"),
    }
    let mp_nonzero_cob = vec![1_u8, 0, 1, 1, 0, 1];
    match solve_z2_target(&mp_sys, &mp_rk, &mp_nonzero_cob).expect("mp cob control") {
        Z2TargetDecision::Exact {
            global_witness,
            cohomology_coords,
        } => {
            assert_eq!(cohomology_coords, vec![0]);
            assert_eq!(mp_sys.eval_d0(&global_witness), Ok(mp_nonzero_cob));
        }
        other => panic!("expected Exact on nonzero coboundary, got {other:?}"),
    }

    // 2. GHZ (6 vars, 4 contexts, rank = 3, dim ker = 3, dim H^1 = 1).
    let (ghz_sys, ghz_target, ghz_flip) = z2_fixture_ghz().expect("ghz fixture");
    assert!(ghz_sys.all_even_degrees);
    let ghz_rk = analyze_z2_cech(&ghz_sys).expect("ghz rank");
    assert_eq!(
        (ghz_rk.num_vars, ghz_rk.num_ctxs, ghz_rk.rank_d0, ghz_rk.dim_ker_d0, ghz_rk.dim_im_d0, ghz_rk.dim_h1),
        (6, 4, 3, 3, 3, 1)
    );
    assert_eq!(
        count_local_context_sections(&ghz_sys, &ghz_target),
        Ok(vec![4, 4, 4, 4])
    );
    match solve_z2_target(&ghz_sys, &ghz_rk, &ghz_target).expect("ghz solve") {
        Z2TargetDecision::Obstructed {
            dual_certificate,
            cohomology_coords,
        } => {
            assert_eq!(dual_certificate, vec![1, 1, 1, 1]);
            assert_eq!(cohomology_coords, vec![1]);
            assert_eq!(ghz_sys.eval_d0_transpose(&dual_certificate), Ok(vec![0; 6]));
            assert_eq!(z2_dot(&dual_certificate, &ghz_target), Ok(1));
        }
        other => panic!("expected Obstructed on GHZ, got {other:?}"),
    }
    match solve_z2_target(&ghz_sys, &ghz_rk, &ghz_flip).expect("ghz flip control") {
        Z2TargetDecision::Exact {
            global_witness,
            cohomology_coords,
        } => {
            assert_eq!(cohomology_coords, vec![0]);
            assert_eq!(ghz_sys.eval_d0(&global_witness), Ok(ghz_flip));
            // Verify sign-product bridge `sgn(false)=1, sgn(true)=-1` gives -1 on all 4 contexts.
            let sgn = |b: u8| -> i64 { if b == 1 { -1 } else { 1 } };
            for ctx in &ghz_sys.contexts {
                let prod = sgn(global_witness[ctx[0]])
                    * sgn(global_witness[ctx[1]])
                    * sgn(global_witness[ctx[2]]);
                assert_eq!(prod, -1);
            }
        }
        other => panic!("expected Exact on GHZ flipped control, got {other:?}"),
    }

    // 3. 3-window Specker / DER-52 triangle (3 vars, 3 contexts, rank = 2, dim ker = 1, dim H^1 = 1).
    let (sp_sys, sp_frust, sp_ones) = z2_fixture_specker_triangle().expect("specker fixture");
    let sp_rk = analyze_z2_cech(&sp_sys).expect("specker rank");
    assert_eq!(
        (sp_rk.num_vars, sp_rk.num_ctxs, sp_rk.rank_d0, sp_rk.dim_ker_d0, sp_rk.dim_im_d0, sp_rk.dim_h1),
        (3, 3, 2, 1, 2, 1)
    );
    assert_eq!(
        count_local_context_sections(&sp_sys, &sp_frust),
        Ok(vec![2, 2, 2])
    );
    for tgt in [&sp_frust, &sp_ones] {
        match solve_z2_target(&sp_sys, &sp_rk, tgt).expect("specker solve") {
            Z2TargetDecision::Obstructed {
                dual_certificate,
                cohomology_coords,
            } => {
                assert_eq!(dual_certificate, vec![1, 1, 1]);
                assert_eq!(cohomology_coords, vec![1]);
            }
            other => panic!("expected Obstructed on Specker triangle, got {other:?}"),
        }
    }
    let (ones_mask, ones_dec) =
        verify_all_even_odd_contexts_obstruction(&sp_sys).expect("DER-116 Part A bridge");
    assert_eq!(ones_mask, vec![1, 1, 1]);
    assert!(matches!(ones_dec, Z2TargetDecision::Obstructed { .. }));

    // 4. 4-context even-degree cycle control (4 vars, 4 contexts, rank = 3, dim H^1 = 1)
    //    and 3-context odd-degree path control (4 vars, 3 contexts, rank = 3, dim H^1 = 0).
    let (c4_sys, c4_ones, c4_odd) = z2_fixture_four_context_even_control().expect("c4 control");
    assert!(c4_sys.all_even_degrees);
    let c4_rk = analyze_z2_cech(&c4_sys).expect("c4 rank");
    assert_eq!((c4_rk.rank_d0, c4_rk.dim_ker_d0, c4_rk.dim_h1), (3, 1, 1));
    assert!(matches!(
        solve_z2_target(&c4_sys, &c4_rk, &c4_ones),
        Ok(Z2TargetDecision::Exact { .. })
    ));
    assert!(matches!(
        solve_z2_target(&c4_sys, &c4_rk, &c4_odd),
        Ok(Z2TargetDecision::Obstructed { .. })
    ));

    let (p3_sys, p3_ones) = z2_fixture_three_context_path_control().expect("p3 control");
    assert!(!p3_sys.all_even_degrees);
    let p3_rk = analyze_z2_cech(&p3_sys).expect("p3 rank");
    assert_eq!((p3_rk.rank_d0, p3_rk.dim_ker_d0, p3_rk.dim_h1), (3, 1, 0));
    assert!(matches!(
        solve_z2_target(&p3_sys, &p3_rk, &p3_ones),
        Ok(Z2TargetDecision::Exact { .. })
    ));
}

#[test]
fn der14502_local_global_obstruction_schema_and_owe33_vs_owe28() {
    let s = replay_local_global_obstruction_schema().expect("DER-14502 schema replay");

    // Instance 1: DER-13004 reasoning report closure.
    assert_eq!(s.r12_left_only.domain, LocalGlobalDomain::ReasoningReportClosure);
    assert!(s.r12_left_only.local_fine && !s.r12_left_only.global_exists && s.r12_left_only.obstruction_inhabited);
    assert_eq!(s.r12_left_only.obstruction_witness_count, 2);
    assert!(s.r12_right_only.local_fine && !s.r12_right_only.global_exists && s.r12_right_only.obstruction_inhabited);
    assert_eq!(s.r12_right_only.obstruction_witness_count, 2);
    assert!(s.r12_joint.local_fine && s.r12_joint.global_exists && !s.r12_joint.obstruction_inhabited);

    assert!(s.indicator_omitted_audit.local_fine && !s.indicator_omitted_audit.global_exists);
    assert_eq!(s.indicator_omitted_audit.obstruction_witness_count, 2);
    assert!(s.indicator_full_audit.local_fine && s.indicator_full_audit.global_exists);
    assert_eq!(s.indicator_full_audit.obstruction_witness_count, 0);

    assert_eq!(s.bounded_report_systems_checked, 512);
    assert_eq!(
        s.bounded_report_exact_count + s.bounded_report_obstructed_count,
        512
    );
    assert!(s.bounded_report_exact_count > 0 && s.bounded_report_obstructed_count > 0);

    // Instance 2: DER-116 / DER-14501 Z/2 contextuality.
    assert_eq!(s.mermin_peres_audit.domain, LocalGlobalDomain::Z2Contextuality);
    assert!(s.mermin_peres_audit.local_fine && !s.mermin_peres_audit.global_exists);
    assert_eq!(s.mermin_peres_audit.obstruction_witness_count, 1);
    assert!(s.mermin_peres_even_audit.local_fine && s.mermin_peres_even_audit.global_exists);
    assert_eq!(s.mermin_peres_even_audit.global_section_count, 16);

    assert!(s.ghz_audit.local_fine && !s.ghz_audit.global_exists);
    assert_eq!(s.ghz_audit.obstruction_witness_count, 1);
    assert!(s.ghz_flipped_audit.local_fine && s.ghz_flipped_audit.global_exists);
    assert_eq!(s.ghz_flipped_audit.global_section_count, 8);

    assert!(s.specker_audit.local_fine && !s.specker_audit.global_exists);
    assert_eq!(s.specker_audit.obstruction_witness_count, 1);

    // Instance 3: DER-361 gauge holonomy.
    assert_eq!(s.holonomy_double_flip_audit.domain, LocalGlobalDomain::GaugeHolonomy);
    assert!(s.holonomy_double_flip_audit.local_fine && !s.holonomy_double_flip_audit.global_exists);
    assert_eq!(s.holonomy_double_flip_audit.local_section_counts, vec![2]);
    assert_eq!(s.holonomy_double_flip_audit.obstruction_witness_count, 2);

    assert!(s.holonomy_diamond_audit.local_fine && s.holonomy_diamond_audit.global_exists);
    assert_eq!(s.holonomy_diamond_audit.global_section_count, 2);
    assert_eq!(s.holonomy_diamond_audit.obstruction_witness_count, 0);

    assert!(s.holonomy_three_cycle_audit.local_fine && !s.holonomy_three_cycle_audit.global_exists);
    assert_eq!(s.holonomy_three_cycle_audit.local_section_counts, vec![6]);
    assert_eq!(s.holonomy_three_cycle_audit.obstruction_witness_count, 6);

    assert!(s.holonomy_klein4_audit.local_fine && !s.holonomy_klein4_audit.global_exists);
    assert_eq!(s.holonomy_klein4_audit.local_section_counts, vec![30]);
    assert_eq!(s.holonomy_klein4_audit.obstruction_witness_count, 30);
    assert!(s.holonomy_klein4_each_single_loop_fixes_pair);

    // OWE-33 vs OWE-28 (`WLEM`) separation & equivalence checks:
    // Every Heyting algebra of size <= 4 (3-chain, 4-chain, 4-diamond Bool x Bool) has WLEM == top,
    // while Fork5 (5 upsets of 3-world fork) has 3/5 WLEM and 3/5 SignPropFamily gluing!
    assert!(s.owe33_closure_equivalence_verified);
    assert_eq!(s.owe28_chain3_propositions, 3);
    assert_eq!(s.owe28_chain3_lem_holds, 2);
    assert_eq!(s.owe28_chain3_wlem_holds, 3);
    assert_eq!(s.owe28_chain3_sign_glues, 3);
    assert_eq!(s.owe28_chain4_propositions, 4);
    assert_eq!(s.owe28_chain4_wlem_holds, 4);
    assert_eq!(s.owe28_chain4_sign_glues, 4);
    assert_eq!(s.owe28_diamond4_propositions, 4);
    assert_eq!(s.owe28_diamond4_wlem_holds, 4);
    assert_eq!(s.owe28_diamond4_sign_glues, 4);
    assert_eq!(s.owe28_branch5_propositions, 5);
    assert_eq!(s.owe28_branch5_wlem_holds, 3);
    assert_eq!(s.owe28_branch5_sign_glues, 3);
    assert!(s.owe28_sign_glues_iff_wlem_verified);
}

#[test]
fn der14503_simplicial_cochain_complexes_up_to_degree_6_and_adapters() {
    // 1. Hollow triangle dDelta^2 ~= S^1: beta = (1, 1).
    let h_tri = SimplicialComplex::hollow_simplex_boundary("hollow_triangle", 2).expect("dDelta^2");
    let h_tri_rep = analyze_simplicial_cohomology(&h_tri).expect("dDelta^2 rep");
    assert_eq!(h_tri_rep.f_vector, vec![3, 3]);
    assert_eq!(h_tri_rep.betti_numbers, vec![1, 1]);
    assert_eq!(
        h_tri_rep.degrees.iter().map(|d| (d.rank_dk, d.dim_zk, d.dim_bk)).collect::<Vec<_>>(),
        vec![(2, 1, 0), (0, 3, 2)]
    );
    assert_eq!(h_tri_rep.euler_simplex_alt_sum, 0);

    // 2. Solid triangle Delta^2: beta = (1, 0, 0).
    let s_tri = SimplicialComplex::solid_simplex("solid_triangle", 2).expect("Delta^2");
    let s_tri_rep = analyze_simplicial_cohomology(&s_tri).expect("Delta^2 rep");
    assert_eq!(s_tri_rep.f_vector, vec![3, 3, 1]);
    assert_eq!(s_tri_rep.betti_numbers, vec![1, 0, 0]);
    assert_eq!(
        s_tri_rep.degrees.iter().map(|d| (d.rank_dk, d.dim_zk, d.dim_bk)).collect::<Vec<_>>(),
        vec![(2, 1, 0), (1, 2, 2), (0, 1, 1)]
    );
    assert_eq!(s_tri_rep.euler_simplex_alt_sum, 1);

    // 3. Hollow tetrahedron dDelta^3 ~= S^2 (DER-55): beta = (1, 0, 1).
    let h_tet =
        SimplicialComplex::hollow_simplex_boundary("hollow_tetrahedron", 3).expect("dDelta^3");
    let h_tet_rep = analyze_simplicial_cohomology(&h_tet).expect("dDelta^3 rep");
    assert_eq!(h_tet_rep.f_vector, vec![4, 6, 4]);
    assert_eq!(h_tet_rep.betti_numbers, vec![1, 0, 1]);
    assert_eq!(
        h_tet_rep.degrees.iter().map(|d| (d.rank_dk, d.dim_zk, d.dim_bk)).collect::<Vec<_>>(),
        vec![(3, 1, 0), (3, 3, 3), (0, 4, 3)]
    );
    assert_eq!(h_tet_rep.euler_simplex_alt_sum, 2);

    // 4. Solid tetrahedron Delta^3: beta = (1, 0, 0, 0).
    let s_tet = SimplicialComplex::solid_simplex("solid_tetrahedron", 3).expect("Delta^3");
    let s_tet_rep = analyze_simplicial_cohomology(&s_tet).expect("Delta^3 rep");
    assert_eq!(s_tet_rep.f_vector, vec![4, 6, 4, 1]);
    assert_eq!(s_tet_rep.betti_numbers, vec![1, 0, 0, 0]);
    assert_eq!(
        s_tet_rep.degrees.iter().map(|d| (d.rank_dk, d.dim_zk, d.dim_bk)).collect::<Vec<_>>(),
        vec![(3, 1, 0), (3, 3, 3), (1, 3, 3), (0, 1, 1)]
    );
    assert_eq!(s_tet_rep.euler_simplex_alt_sum, 1);

    // 5. Hollow pentachoron dDelta^4 ~= S^3: beta = (1, 0, 0, 1).
    let h_pent =
        SimplicialComplex::hollow_simplex_boundary("hollow_pentachoron", 4).expect("dDelta^4");
    let h_pent_rep = analyze_simplicial_cohomology(&h_pent).expect("dDelta^4 rep");
    assert_eq!(h_pent_rep.f_vector, vec![5, 10, 10, 5]);
    assert_eq!(h_pent_rep.betti_numbers, vec![1, 0, 0, 1]);
    assert_eq!(
        h_pent_rep.degrees.iter().map(|d| (d.rank_dk, d.dim_zk, d.dim_bk)).collect::<Vec<_>>(),
        vec![(4, 1, 0), (6, 4, 4), (4, 6, 6), (0, 5, 4)]
    );
    assert_eq!(h_pent_rep.euler_simplex_alt_sum, 0);

    // 6. Solid pentachoron Delta^4 (DER-55): beta = (1, 0, 0, 0, 0).
    let s_pent = SimplicialComplex::solid_simplex("solid_pentachoron", 4).expect("Delta^4");
    let s_pent_rep = analyze_simplicial_cohomology(&s_pent).expect("Delta^4 rep");
    assert_eq!(s_pent_rep.f_vector, vec![5, 10, 10, 5, 1]);
    assert_eq!(s_pent_rep.betti_numbers, vec![1, 0, 0, 0, 0]);
    assert_eq!(
        s_pent_rep.degrees.iter().map(|d| (d.rank_dk, d.dim_zk, d.dim_bk)).collect::<Vec<_>>(),
        vec![(4, 1, 0), (6, 4, 4), (4, 6, 6), (1, 4, 4), (0, 1, 1)]
    );
    assert_eq!(s_pent_rep.euler_simplex_alt_sum, 1);

    // 7. Higher-degree IMG-01 slice checks (degrees 5 and 6): dDelta^5, Delta^5, dDelta^6, Delta^6.
    let h_5 = SimplicialComplex::hollow_simplex_boundary("hollow_5simplex", 5).expect("dDelta^5");
    let h_5_rep = analyze_simplicial_cohomology(&h_5).expect("dDelta^5 rep");
    assert_eq!(h_5_rep.f_vector, vec![6, 15, 20, 15, 6]);
    assert_eq!(h_5_rep.betti_numbers, vec![1, 0, 0, 0, 1]);

    let s_5 = SimplicialComplex::solid_simplex("solid_5simplex", 5).expect("Delta^5");
    let s_5_rep = analyze_simplicial_cohomology(&s_5).expect("Delta^5 rep");
    assert_eq!(s_5_rep.betti_numbers, vec![1, 0, 0, 0, 0, 0]);

    let h_6 = SimplicialComplex::hollow_simplex_boundary("hollow_6simplex", 6).expect("dDelta^6");
    let h_6_rep = analyze_simplicial_cohomology(&h_6).expect("dDelta^6 rep");
    assert_eq!(h_6_rep.f_vector, vec![7, 21, 35, 35, 21, 7]);
    assert_eq!(h_6_rep.betti_numbers, vec![1, 0, 0, 0, 0, 1]);

    let s_6 = SimplicialComplex::solid_simplex("solid_6simplex", 6).expect("Delta^6");
    let s_6_rep = analyze_simplicial_cohomology(&s_6).expect("Delta^6 rep");
    assert_eq!(s_6_rep.f_vector, vec![7, 21, 35, 35, 21, 7, 1]);
    assert_eq!(s_6_rep.f_vector.iter().sum::<usize>(), 127);
    assert_eq!(s_6_rep.betti_numbers, vec![1, 0, 0, 0, 0, 0, 0]);
    for deg in &s_6_rep.degrees {
        assert!(deg.torsion_factors.is_empty());
    }

    // 8. Face identity, rooted cone homotopy on Delta^1..=Delta^6, RP^2 Z/2-torsion check,
    //    and DER-55 / DER-206 adapters.
    assert_eq!(
        verify_delete_slot_comm(&[10, 20, 30, 40, 50, 60, 70, 80, 90]),
        Ok(36)
    );
    for dim_n in 1..=6_usize {
        assert_eq!(verify_solid_simplex_cone_homotopy(dim_n), Ok(dim_n));
    }

    // Minimal 6-vertex, 15-link, 10-triangle triangulation of RP^2:
    // H^0 = Z, H^1 = 0, H^2 = Z/2 (free Betti [1, 0, 0], torsion [2] in degree 2!).
    let rp2_verts: Vec<Vec<usize>> = (0..6).map(|v| vec![v]).collect();
    let mut rp2_links = Vec::new();
    for u in 0..6_usize {
        for v in (u + 1)..6_usize {
            rp2_links.push(vec![u, v]);
        }
    }
    let rp2_tris = vec![
        vec![0, 1, 2],
        vec![0, 1, 4],
        vec![0, 2, 5],
        vec![0, 3, 4],
        vec![0, 3, 5],
        vec![1, 2, 3],
        vec![1, 3, 5],
        vec![1, 4, 5],
        vec![2, 3, 4],
        vec![2, 4, 5],
    ];
    let rp2 = SimplicialComplex::new_checked("rp2_6vertex", 6, vec![rp2_verts, rp2_links, rp2_tris])
        .expect("rp2 complex");
    let rp2_rep = analyze_simplicial_cohomology(&rp2).expect("rp2 cohomology");
    assert_eq!(rp2_rep.f_vector, vec![6, 15, 10]);
    assert_eq!(rp2_rep.betti_numbers, vec![1, 0, 0]);
    assert_eq!(rp2_rep.degrees[2].torsion_factors, vec![2]);
    assert_eq!(rp2_rep.euler_simplex_alt_sum, 1);

    assert_eq!(verify_der55_and_der206_adapters(), Ok((1, 8, 4, true)));
}

#[test]
fn stage5_checked_arithmetic_and_model_refusal_paths() {
    // 1. Checked arithmetic overflow/underflow/div-zero/cast refusals.
    assert_eq!(ck_add(usize::MAX, 1, "add"), Err(Refused::Overflow { op: "add" }));
    assert_eq!(ck_sub(0, 1, "sub"), Err(Refused::Overflow { op: "sub" }));
    assert_eq!(ck_mul(usize::MAX, 2, "mul"), Err(Refused::Overflow { op: "mul" }));
    assert_eq!(ck_div(7, 0, "div0"), Err(Refused::Overflow { op: "div0" }));
    assert_eq!(ck_rem(7, 0, "rem0"), Err(Refused::Overflow { op: "rem0" }));
    assert_eq!(ck_shl_usize(1, 200, "shl"), Err(Refused::Overflow { op: "shl" }));
    assert_eq!(ck_shr_usize(1, 200, "shr"), Err(Refused::Overflow { op: "shr" }));
    assert_eq!(ck_u32(usize::MAX, "u32"), Err(Refused::Overflow { op: "u32" }));
    assert_eq!(ck_u8_from_usize(256, "u8"), Err(Refused::Overflow { op: "u8" }));
    assert_eq!(ck_usize_from_u8(7, "from_u8"), Ok(7));
    assert_eq!(ck_i128_from_usize(9, "i128"), Ok(9));
    assert_eq!(ck_i128_from_i64(-9, "i128_i64"), Ok(-9));
    assert_eq!(
        ck_usize_from_i128(-1, "neg_usize"),
        Err(Refused::Overflow { op: "neg_usize" })
    );

    assert_eq!(ck_add_i64(i64::MAX, 1, "i64+"), Err(Refused::Overflow { op: "i64+" }));
    assert_eq!(ck_sub_i64(i64::MIN, 1, "i64-"), Err(Refused::Overflow { op: "i64-" }));
    assert_eq!(ck_mul_i64(i64::MAX, 2, "i64*"), Err(Refused::Overflow { op: "i64*" }));
    assert_eq!(ck_neg_i64(i64::MIN, "i64n"), Err(Refused::Overflow { op: "i64n" }));

    assert_eq!(ck_add_i128(i128::MAX, 1, "i128+"), Err(Refused::Overflow { op: "i128+" }));
    assert_eq!(ck_sub_i128(i128::MIN, 1, "i128-"), Err(Refused::Overflow { op: "i128-" }));
    assert_eq!(ck_mul_i128(i128::MAX, 2, "i128*"), Err(Refused::Overflow { op: "i128*" }));
    assert_eq!(ck_div_i128(5, 0, "i128/0"), Err(Refused::Overflow { op: "i128/0" }));
    assert_eq!(ck_rem_i128(5, 0, "i128%0"), Err(Refused::Overflow { op: "i128%0" }));
    assert_eq!(ck_neg_i128(i128::MIN, "i128n"), Err(Refused::Overflow { op: "i128n" }));
    assert_eq!(ck_abs_i128(i128::MIN, "i128a"), Err(Refused::Overflow { op: "i128a" }));
    assert_eq!(alt_sign_i128(0), Ok(1));
    assert_eq!(alt_sign_i128(1), Ok(-1));

    // 2. DomainBound and InvalidModel refusals across all 4 Stage 5 subsystems.
    assert_eq!(
        DirectedGraph::new_checked(MAX_GRAPH_PLACES + 1, Vec::new()),
        Err(Refused::DomainBound {
            param: "num_places",
            given: MAX_GRAPH_PLACES + 1,
            max: MAX_GRAPH_PLACES,
        })
    );
    let too_many_links = vec![GraphLink { src: 0, tgt: 0, tally: 0 }; MAX_GRAPH_LINKS + 1];
    assert_eq!(
        DirectedGraph::new_checked(1, too_many_links),
        Err(Refused::DomainBound {
            param: "num_links",
            given: MAX_GRAPH_LINKS + 1,
            max: MAX_GRAPH_LINKS,
        })
    );
    assert!(matches!(
        DirectedGraph::new_checked(2, vec![GraphLink { src: 0, tgt: 2, tally: 1 }]),
        Err(Refused::InvalidModel { .. })
    ));

    let g = graph_fixture_chain().expect("chain");
    assert!(matches!(
        graph_coboundary0(&g, &[0, 1]),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        eval_walk_tally(&g, &[1], &[], 0, 0),
        Err(Refused::InvalidModel { .. })
    ));

    assert_eq!(
        Z2CechSystem::from_contexts_checked(MAX_CECH_VARS + 1, Vec::new()),
        Err(Refused::DomainBound {
            param: "num_vars",
            given: MAX_CECH_VARS + 1,
            max: MAX_CECH_VARS,
        })
    );
    assert_eq!(
        Z2CechSystem::from_contexts_checked(1, vec![vec![0]; MAX_CECH_CTXS + 1]),
        Err(Refused::DomainBound {
            param: "num_ctxs",
            given: MAX_CECH_CTXS + 1,
            max: MAX_CECH_CTXS,
        })
    );
    assert!(matches!(
        Z2CechSystem::from_contexts_checked(2, vec![vec![2]]),
        Err(Refused::InvalidModel { .. })
    ));
    let (sp, _, _) = z2_fixture_specker_triangle().expect("sp");
    assert!(matches!(sp.eval_d0(&[0, 2, 0]), Err(Refused::InvalidModel { .. })));
    assert!(matches!(z2_dot(&[0, 1], &[0]), Err(Refused::InvalidModel { .. })));

    assert!(matches!(
        audit_report_closure_instance("bad", 0, 2, &[], &[]),
        Err(Refused::InvalidModel { .. })
    ));
    let (c4_sys, _, _) = z2_fixture_four_context_even_control().expect("c4");
    assert!(matches!(
        audit_contextuality_instance("bad_target", &c4_sys, &[0, 1]),
        Err(Refused::InvalidModel { .. })
    ));

    assert_eq!(
        SimplicialComplex::new_checked(
            "too_many_verts",
            MAX_SIMPLICIAL_VERTICES + 1,
            vec![vec![vec![0]]],
        ),
        Err(Refused::DomainBound {
            param: "simplicial_num_vertices",
            given: MAX_SIMPLICIAL_VERTICES + 1,
            max: MAX_SIMPLICIAL_VERTICES,
        })
    );
    assert!(matches!(
        SimplicialComplex::solid_simplex("too_high_dim", MAX_SIMPLICIAL_DIM + 1),
        Err(Refused::DomainBound { .. })
    ));
    // Missing boundary face [1] for 1-simplex [0, 1] -> InvalidModel.
    assert!(matches!(
        SimplicialComplex::new_checked(
            "missing_face",
            2,
            vec![vec![vec![0]], vec![vec![0, 1]]],
        ),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(delete_slot(&[], 0), Err(Refused::InvalidModel { .. })));
    assert!(matches!(
        checked_mat_mul_i128(&[vec![1, 2]], 2, &[vec![1]], 1),
        Err(Refused::InvalidModel { .. })
    ));
    // Ragged B must be refused even when A has zero rows or all-zero entries.
    assert!(matches!(
        checked_mat_mul_i128(&[], 1, &[vec![1, 2, 3]], 1),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        checked_mat_mul_i128(&[vec![0]], 1, &[vec![1, 2, 3]], 1),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        bareiss_rank_i128(&[vec![1, 2], vec![3]], 2),
        Err(Refused::InvalidModel { .. })
    ));
    assert!(matches!(
        smith_invariant_factors_i128(&[vec![1, 2], vec![3]], 2),
        Err(Refused::InvalidModel { .. })
    ));

    // Non-homomorphism FiniteWPath is refused at construction, and struct-literal
    // FiniteHFamily with mismatched arrow endpoints is refused by holonomy audit.
    let xor = omega_codex_kernels::spine::information::witnessed_identity_stage3::stage3_xor_obs();
    let off =
        omega_codex_kernels::spine::information::witnessed_identity_stage3::stage3_off_image_obs();
    assert!(
        omega_codex_kernels::spine::information::witnessed_identity_stage3::FiniteWPath::from_parts_checked(
            xor.clone(),
            xor.clone(),
            omega_codex_kernels::spine::information::witnessed_identity_stage3::FiniteBij::from_fwd(
                vec![0, 1],
            )
            .expect("bij"),
            omega_codex_kernels::spine::information::witnessed_identity_stage3::FiniteBij::from_fwd(
                vec![1, 0],
            )
            .expect("flip"),
        )
        .is_err()
    );
    let mismatched_iso =
        omega_codex_kernels::spine::information::witnessed_identity_stage3::FiniteWPath::id_path(
            &xor,
        )
        .expect("id_xor");
    let forged_fam =
        omega_codex_kernels::spine::information::higher_categories_stage4::FiniteHFamily {
            objects: vec![
                omega_codex_kernels::spine::information::higher_categories_stage4::HeteroFamilyObj {
                    car_tag: omega_codex_kernels::spine::information::higher_categories_stage4::CarrierTypeTag::BoolType,
                    res_tag: omega_codex_kernels::spine::information::higher_categories_stage4::ReadoutTypeTag::BoolReadout,
                    obs: off,
                },
            ],
            arrows: vec![
                omega_codex_kernels::spine::information::higher_categories_stage4::DeclaredFamilyArrow {
                    src: 0,
                    tgt: 0,
                    iso: mismatched_iso,
                },
            ],
        };
    assert!(matches!(
        omega_codex_kernels::spine::information::cohomology_stage5::audit_gauge_holonomy_instance(
            "forged_holonomy",
            &forged_fam,
            2
        ),
        Err(Refused::InvalidModel { .. })
    ));

    // Empty graph (`num_places == 0`) has uninhabited place type, so eval_walk_tally must refuse
    // any endpoint while solve_exact_potential on the empty cochain still succeeds cleanly.
    let empty_g = DirectedGraph::new_checked(0, Vec::new()).expect("empty graph");
    let empty_an = analyze_graph_cohomology(&empty_g).expect("empty graph analysis");
    assert_eq!(solve_exact_potential(&empty_g, &empty_an, &[]), Ok(Vec::new()));
    assert_eq!(
        eval_walk_tally(&empty_g, &[], &[], 0, 0),
        Err(Refused::InvalidModel {
            reason: "eval_walk_tally endpoint out of range",
        })
    );
    assert_eq!(
        eval_walk_tally(&empty_g, &[], &[], 999, 999),
        Err(Refused::InvalidModel {
            reason: "eval_walk_tally endpoint out of range",
        })
    );

    // Struct-literal bypass negative controls across DirectedGraph, GraphCohomologyAnalysis,
    // Z2CechSystem, Z2RankAnalysis, and SimplicialComplex:
    let bad_self_loop_graph = DirectedGraph {
        num_places: 1,
        links: vec![GraphLink { src: 99, tgt: 99, tally: 5 }],
    };
    assert!(matches!(
        omega_codex_kernels::spine::information::cohomology_stage5::graph_d0_matrix(
            &bad_self_loop_graph
        ),
        Err(Refused::InvalidModel { .. })
    ));
    let over_cap_graph = DirectedGraph {
        num_places: MAX_GRAPH_PLACES + 1,
        links: Vec::new(),
    };
    assert!(matches!(
        analyze_graph_cohomology(&over_cap_graph),
        Err(Refused::DomainBound { param: "num_places", .. })
    ));
    let mut forged_graph_an = analyze_graph_cohomology(&g).expect("chain analysis");
    forged_graph_an.root_of_place = vec![0, 1, 2];
    assert!(matches!(
        check_h0_cocycle_and_component_constancy(&g, &forged_graph_an, &[0, 0, 0]),
        Err(Refused::InvalidModel { .. })
    ));

    let forged_cech = Z2CechSystem {
        num_vars: 1,
        num_ctxs: 1,
        contexts: vec![vec![0]],
        d0_rows: vec![vec![0]],
        var_degrees: vec![0],
        all_even_degrees: true,
    };
    assert!(matches!(
        verify_all_even_odd_contexts_obstruction(&forged_cech),
        Err(Refused::InvalidModel { .. })
    ));
    let nonbit_cech = Z2CechSystem {
        num_vars: 1,
        num_ctxs: 1,
        contexts: vec![vec![0]],
        d0_rows: vec![vec![2]],
        var_degrees: vec![1],
        all_even_degrees: false,
    };
    assert!(matches!(
        analyze_z2_cech(&nonbit_cech),
        Err(Refused::InvalidModel { .. })
    ));
    let mut forged_sp_rk = analyze_z2_cech(&sp).expect("sp rank");
    forged_sp_rk.dual_parity_basis.clear();
    assert!(matches!(
        solve_z2_target(&sp, &forged_sp_rk, &[0, 0, 0]),
        Err(Refused::InvalidModel { .. })
    ));

    let unsorted_complex = SimplicialComplex {
        name: "unsorted_0_simplices",
        num_vertices: 3,
        simplices_by_dim: vec![vec![vec![1], vec![0], vec![2]], vec![vec![0, 1]]],
    };
    assert!(matches!(
        unsorted_complex.coboundary_matrix(0),
        Err(Refused::InvalidModel { .. })
    ));
    let oob_complex = SimplicialComplex {
        name: "oob_vertex",
        num_vertices: 0,
        simplices_by_dim: vec![vec![vec![99]]],
    };
    assert!(matches!(
        analyze_simplicial_cohomology(&oob_complex),
        Err(Refused::InvalidModel { .. })
    ));
    let empty_levels_complex = SimplicialComplex {
        name: "empty_levels",
        num_vertices: 0,
        simplices_by_dim: Vec::new(),
    };
    assert!(matches!(
        analyze_simplicial_cohomology(&empty_levels_complex),
        Err(Refused::DomainBound { param: "simplicial_dim_levels", .. })
    ));
}
