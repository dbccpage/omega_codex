use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::fixed_precision::{pslq, BinaryPrecision, RelationSearch};
use engine_number_theory::rational::rq;
use omega_mub::native::exact::d6_exact_sos::is_psd_cyc24;
use omega_mub::native::exact::mub6_cover::cover_pinned_torus;
use omega_mub::native::exact::mub6_indirect_attainment::{
    replay_indirect_wall_attainment, replay_product_ceilings,
};
use omega_mub::native::exact::mub6_wall_attainment::replay_pinned_wall_attainment;

#[test]
fn pinned_attainment_checks_all_probabilities() {
    let receipt = replay_pinned_wall_attainment().unwrap();
    assert_eq!(receipt.overlaps_checked, 18);
    assert_eq!(receipt.democratic_counts, [[2, 2, 2]; 3]);
}

#[test]
fn archived_quadrant_cover_replays_and_respects_budget() {
    let receipt = cover_pinned_torus(Some(0), 60, 5_000_000).unwrap();
    assert!(receipt.coverage.is_complete());
    assert_eq!(receipt.nodes_examined, 177);
    assert_eq!(receipt.coverage.certified, 52);
    assert_eq!(receipt.coverage.off_torus, 37);
    assert_eq!(receipt.coverage.max_depth_used, 10);
    let gap = receipt.coverage.min_gap.unwrap() * rq(5, 6);
    assert!(gap >= rq(5_721_009, 1_000_000_000_000));
    assert!(gap < rq(5_721_010, 1_000_000_000_000));

    let limited = cover_pinned_torus(Some(0), 60, 1).unwrap();
    assert_eq!(limited.nodes_examined, 1);
    assert!(!limited.coverage.is_complete());
    assert!(cover_pinned_torus(Some(1024), 60, 1).is_err());
}

#[test]
fn indirect_attainment_checks_published_profile_and_stationarity() {
    let receipt = replay_indirect_wall_attainment().unwrap();
    assert_eq!(receipt.overlaps_checked, 18);
    assert_eq!(receipt.stationary_coordinates_checked, 6);
    assert_eq!(
        receipt.profile,
        [[2, 2, 1, 1, 0, 0], [2, 2, 1, 1, 0, 0], [0, 0, 0, 0, 2, 4]]
    );
}

#[test]
fn strict_psd_rejects_a_non_hermitian_gram() {
    let nonsymmetric = vec![
        vec![Cyc24::one(), Cyc24::from_int(3)],
        vec![Cyc24::zero(), Cyc24::one()],
    ];
    assert!(!is_psd_cyc24(&nonsymmetric));
    assert!(!is_psd_cyc24(&[vec![Cyc24::one().add(&Cyc24::i())]]));
}

#[test]
fn bounded_pslq_finds_a_known_relation_and_respects_coefficient_limit() {
    let p = BinaryPrecision::new(256);
    let tolerance = p.from_ratio(&rq(1, 1_000_000_000_000_000_000));
    let sqrt2 = p.sqrt(&p.from_integer(2));
    let sqrt8 = p.sqrt(&p.from_integer(8));
    let result = pslq(&p, &[sqrt2.clone(), sqrt8], &tolerance, 20, 1000);
    let RelationSearch::Candidate(relation) = result else {
        panic!("expected the (2, -1) relation, got {result:?}");
    };
    assert_eq!(relation[0], -2i64 * &relation[1]);
    assert_ne!(relation[1], 0.into());
    assert_eq!(
        pslq(&p, &[p.from_integer(1), sqrt2], &tolerance, 20, 1000),
        RelationSearch::CoefficientLimit
    );
}

#[test]
fn conditioned_product_ceiling_checks_all_six_witnesses() {
    let result = replay_product_ceilings().unwrap();
    assert_eq!(result.ceiling, "4/5");
    assert_eq!(result.aligned_rays_checked, 3);
    assert_eq!(result.conditioned_rays_checked, 6);
}

#[test]
fn d10_consolidated_summary_replays_460_digits_and_exposes_77_pslq_terms() {
    use omega_mub::native::float_check::d10_wall_status::{
        consolidate_d10_summary, D10StabilizerStatus,
    };

    let summary = consolidate_d10_summary(460, false).expect("460-digit d=10 summary");
    assert_eq!(summary.authority_effect, "None");
    assert_eq!(summary.global_optimum_status, "OPEN");
    assert_eq!(summary.critical_ray.working_decimal_digits, 460);
    assert!(summary.critical_ray.stationarity_bound_satisfied);
    assert!(summary.critical_ray.agrees_with_archived_precision);
    assert_eq!(summary.pslq_exclusions.total_bounded_searches, 77);
    assert_eq!(summary.pslq_exclusions.bound_terms.len(), 11);
    assert_eq!(
        summary.clifford_stabilizer.single_qudit_clifford_elements,
        72_000
    );
    assert_eq!(summary.clifford_stabilizer.nontrivial_unitary_fixers, 0);
    assert_eq!(summary.clifford_stabilizer.antiunitary_fixers, 1);
    assert_eq!(summary.clifford_stabilizer.antiunitary_involutions, 1);
    assert!(summary.clifford_stabilizer.trivial_stabilizer_claim_refuted);
    assert_eq!(
        summary.clifford_stabilizer.stabilizer_status,
        D10StabilizerStatus::Z2AntiunitaryInvolution
    );
    assert_eq!(
        summary.clifford_stabilizer.lean_companion_module,
        "MUB.DimensionTenStabilizer"
    );
    assert_eq!(
        consolidate_d10_summary(59, false),
        Err("Phase A working precision must be between 60 and 1000 decimal digits")
    );
}

#[test]
fn mub_invariant_systems_cli_isolated_locus_honesty_separation_and_fail_closed_controls() {
    use std::process::Command;

    let bin = env!("CARGO_BIN_EXE_mub_invariant_systems");

    // 1. isolated-locus separates orbit/stored kit check from external Q-file Macaulay rank engine.
    let out = Command::new(bin)
        .arg("isolated-locus")
        .output()
        .expect("run mub_invariant_systems isolated-locus");
    assert!(
        out.status.success(),
        "isolated-locus failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("isolated-locus stdout JSON");
    assert_eq!(parsed["authority_effect"], "None");
    assert_eq!(
        parsed["orbit_and_kit_archive"]["verification_mode"],
        "live_72_ray_orbit_recomputation_and_stored_kit_rank_comparison"
    );
    assert_eq!(
        parsed["orbit_and_kit_archive"]["recomputes_macaulay_ranks_from_q"],
        false
    );
    assert_eq!(
        parsed["orbit_and_kit_archive"]["stored_kit_ranks_verified"],
        true
    );
    assert_eq!(
        parsed["independent_macaulay_rank_engine"]["status"],
        "not_run_external_q_artifact_not_supplied"
    );
    assert_eq!(
        parsed["independent_macaulay_rank_engine"]["recomputed_from_scratch"],
        false
    );
    assert_eq!(parsed["orbit_accepted"], true);
    assert_eq!(parsed["independent_ranks_verified"], false);

    // 2. isolated-locus fails closed when an invalid --q-file is supplied.
    let bad_q = Command::new(bin)
        .args(["isolated-locus", "--q-file", "/nonexistent/q-exact.json.gz"])
        .output()
        .expect("run isolated-locus with missing q-file");
    assert!(!bad_q.status.success());

    // 3. published-ratios fails closed when external Zenodo artifact path is omitted and prints expected SHA-256.
    let no_ratios = Command::new(bin)
        .arg("published-ratios")
        .output()
        .expect("run published-ratios without path");
    assert!(!no_ratios.status.success());
    let stderr = String::from_utf8_lossy(&no_ratios.stderr);
    assert!(stderr.contains(omega_mub::published_ratios::V13_ZIP_SHA256));

    // 4. two-circulant stays backward-compatible while adding authority_effect and prop_9_12.
    let two_circ = Command::new(bin)
        .arg("two-circulant")
        .output()
        .expect("run two-circulant");
    assert!(two_circ.status.success());
    let two_circ_json: serde_json::Value =
        serde_json::from_slice(&two_circ.stdout).expect("two-circulant JSON");
    assert_eq!(two_circ_json["authority_effect"], "None");
    assert_eq!(two_circ_json["identities"], 80);
    assert_eq!(two_circ_json["status"], "all_laurent_coefficients_cancel");
    assert_eq!(two_circ_json["prop_9_12"]["accepted"], true);

    // 5. Fast self-contained M2a/M2b/M3 CLI subcommands exit 0 with authority_effect == "None" and accepted == true.
    for cmd in [
        "isolated-wall",
        "quaternionic-v-eq-iu-interval",
        "jaswal-appendix-a2",
        "exceptional-corners",
        "openai-bridge",
    ] {
        let res = Command::new(bin)
            .arg(cmd)
            .output()
            .unwrap_or_else(|err| panic!("run {cmd}: {err}"));
        assert!(
            res.status.success(),
            "CLI subcommand {cmd} failed: {}",
            String::from_utf8_lossy(&res.stderr)
        );
        let val: serde_json::Value =
            serde_json::from_slice(&res.stdout).unwrap_or_else(|err| panic!("{cmd} JSON: {err}"));
        assert_eq!(val["authority_effect"], "None", "subcommand {cmd}");
        assert_eq!(val["accepted"], true, "subcommand {cmd}");
    }

    // 6. Hostile CLI flag parsing fails closed with explicit flag/usage messages (not file-path misrouting).
    let hostile_cli_cases: &[(&[&str], &str)] = &[
        (
            &["published-ratios", "--v13-zip"],
            "missing path after --v13-zip",
        ),
        (
            &["published-ratios", "--unknown-flag"],
            "unknown flag --unknown-flag",
        ),
        (
            &["t1-center-gram", "--unknown"],
            "unknown flag --unknown",
        ),
        (
            &["quaternionic-v-eq-iu-interval", "--cover", "extra"],
            "usage: mub_invariant_systems quaternionic-v-eq-iu-interval [--cover | T_LO T_HI]",
        ),
        (
            &["d10-summary", "--with-pslq", "--with-pslq"],
            "duplicate --with-pslq flag",
        ),
    ];
    for &(args, expected_fragment) in hostile_cli_cases {
        let out = Command::new(bin)
            .args(args)
            .output()
            .unwrap_or_else(|err| panic!("run {args:?}: {err}"));
        assert!(
            !out.status.success(),
            "hostile CLI args {args:?} unexpectedly succeeded"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(expected_fragment),
            "hostile CLI args {args:?} stderr {stderr:?} did not contain {expected_fragment:?}"
        );
    }
}

#[test]
fn runtime_adapter_accepts_m3_exact_suites_and_refuses_floating_input() {
    use omega_mub::runtime_adapter::{evaluate_mub6_json, CodaTerminal, Mub6RuntimeAdapterError};

    for suite in [
        "isolated_wall_attainment",
        "jaswal_appendix_a2",
        "exceptional_corners",
        "open_ai_finite_bridge",
        "first_quadrant_t0_cover",
    ] {
        let req = format!(r#"{{"evidence":{{"kind":"exact_invariant_suite","suite":"{suite}"}}}}"#);
        let eval = evaluate_mub6_json(req.as_bytes()).expect("exact suite must succeed");
        assert_eq!(eval.terminal(), CodaTerminal::StabilizedSurvivor);
        assert!(eval.authority_effect().is_none());
        assert!(!eval.cover_discharged());
    }

    let float_req = br#"{"evidence":{"kind":"floating_diagnostic","objective":0.9775543}}"#;
    let err = evaluate_mub6_json(float_req).expect_err("floating input must be refused");
    assert!(matches!(
        err,
        Mub6RuntimeAdapterError::FloatingEvidenceRefused
    ));
    assert_eq!(err.terminal(), CodaTerminal::Refused);
}
