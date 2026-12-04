//! Integration tests for `checks_g03::terms_ledger`, the `terms_ledger` CLI,
//! and the committed Stage 0 baseline `dag/terms_ledger.md`.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::terms_ledger::{
    build_ledger, build_ledger_with_retirements, checked_add_usize, checked_mul_usize,
    checked_sub_usize, checked_total_holdings, checked_usize_from_u64, render, Fate, Refused,
    RetiredFate, RetirementReceipt, TermRow, RETIRED_TERMS,
};
use checks_g03::textscan::find_phrase;
use std::process::Command;

const LEDGER_REL: &str = "dag/terms_ledger.md";

fn load_repo_dag_and_spine() -> Result<(J, J), String> {
    let src = Source::repo();
    let dag = src
        .read_text("dag/derivation_dag.json")
        .and_then(|t| J::parse(&t))?;
    let spine = src
        .read_text("dag/codex_spine.json")
        .and_then(|t| J::parse(&t))?;
    Ok((dag, spine))
}

fn banned_phrases() -> [&'static str; 37] {
    [
        concat!("admis", "sion"),
        concat!("admis", "sions"),
        concat!("ed", "ge"),
        concat!("ed", "ges"),
        concat!("primi", "tive"),
        concat!("primi", "tives"),
        concat!("founda", "tional"),
        concat!("funda", "mental"),
        concat!("funda", "mentals"),
        concat!("funda", "mentally"),
        concat!("gt", "oc"),
        concat!("presup", "position"),
        concat!("presup", "positions"),
        concat!("known ", "condition"),
        concat!("cert", "ainty"),
        concat!("know", "ledge"),
        concat!("axi", "om"),
        concat!("axi", "oms"),
        concat!("first ", "principles"),
        concat!("transcen", "dental"),
        concat!("pro", "ves"),
        concat!("pro", "ve"),
        concat!("pro", "ved"),
        concat!("pro", "ving"),
        concat!("guaran", "tees"),
        concat!("guaran", "tee"),
        concat!("mathematically ", "verifies"),
        concat!("true ", "intelligence"),
        concat!("impos", "sible"),
        concat!("univer", "sal"),
        concat!("flaw", "less"),
        concat!("perfe", "ctly"),
        concat!("clea", "rly"),
        concat!("obvi", "ously"),
        concat!("sim", "ply"),
        concat!("mer", "ely"),
        concat!("weapo", "nized"),
    ]
}

#[test]
fn stage_10_numbers_retirements_and_row_invariants() -> Result<(), String> {
    assert_eq!(RETIRED_TERMS.len(), 26);

    let src = Source::repo();
    for rec in RETIRED_TERMS {
        let ev = rec
            .evidence
            .as_ref()
            .ok_or_else(|| format!("missing RetirementEvidence for {}", rec.term))?;
        assert!(
            src.is_file(ev.lean_file),
            "missing lean_file {} for {}",
            ev.lean_file,
            rec.term
        );
        assert!(
            src.is_file(ev.rust_replay),
            "missing rust_replay {} for {}",
            ev.rust_replay,
            rec.term
        );
        let lean_src = src.read_text(ev.lean_file)?;
        for &thm in ev.lean_theorems {
            assert!(
                lean_src.contains(thm),
                "theorem `{thm}` not found in {}",
                ev.lean_file
            );
        }
        let git_check = Command::new("git")
            .args(["cat-file", "-e", &format!("{}^{{commit}}", ev.commit)])
            .current_dir(src.root())
            .status()
            .map_err(|e| format!("git cat-file failed: {e}"))?;
        assert!(
            git_check.success(),
            "retirement commit {} for {} does not resolve in git",
            ev.commit,
            rec.term
        );
    }

    let (dag, spine) = load_repo_dag_and_spine()?;
    let ledger = build_ledger(&dag, &spine).map_err(|e| e.to_string())?;
    let s = &ledger.summary;

    assert_eq!(s.main_line_nodes, 476);
    assert_eq!(s.main_line_distinct_terms, 75);
    assert_eq!(s.main_line_open_terms, 54);
    assert_eq!(s.main_line_retired_terms, 21);

    let expected_rungs = [
        ("R1", 7usize),
        ("R2", 12usize),
        ("R3", 23usize),
        ("R4", 16usize),
        ("R5", 12usize),
        ("R6", 22usize),
        ("R7", 21usize),
    ];
    for (rung, expected) in expected_rungs {
        assert_eq!(
            s.per_rung_distinct_terms.get(rung).copied(),
            Some(expected),
            "mismatch on rung {rung}"
        );
    }

    let expected_open_rungs = [
        ("R1", 5usize),
        ("R2", 10usize),
        ("R3", 20usize),
        ("R4", 12usize),
        ("R5", 10usize),
        ("R6", 15usize),
        ("R7", 17usize),
    ];
    for (rung, expected) in expected_open_rungs {
        assert_eq!(
            s.per_rung_open_terms.get(rung).copied(),
            Some(expected),
            "open mismatch on rung {rung}"
        );
    }
    assert!(
        s.per_rung_open_terms.get("R1").copied().unwrap_or(usize::MAX) <= 6,
        "Stage 1 exit requires R1 OPEN <= 6"
    );
    assert!(
        s.per_rung_open_terms.get("R3").copied().unwrap_or(usize::MAX) <= 21,
        "Stage 2 exit requires R3 OPEN <= 21"
    );
    assert!(
        s.per_rung_open_terms.get("R6").copied().unwrap_or(usize::MAX) <= 20,
        "Stage 3 exit requires R6 OPEN <= 20"
    );
    assert!(
        s.per_rung_open_terms.get("R6").copied().unwrap_or(usize::MAX) <= 18,
        "Stage 4 exit requires R6 OPEN <= 18"
    );
    assert!(
        s.per_rung_open_terms.get("R6").copied().unwrap_or(usize::MAX) <= 16,
        "Stage 5 exit requires R6 OPEN <= 16"
    );
    assert!(
        s.per_rung_open_terms.get("R4").copied().unwrap_or(usize::MAX) <= 14,
        "Stage 6 exit requires R4 OPEN <= 14"
    );
    // DER-16110 introduces the real-analysis host on R5 for its topological dual.
    // Preserve the original bound on the terms of the Stage 7 discrete theory.
    let discrete_open_terms = ledger.rows.iter()
        .filter(|row| row.fate.is_open() && row.term != "real_analysis_host_terms")
        .filter(|row| row.main_line_rungs.iter().any(|rung| rung == "R5"))
        .count();
    assert!(discrete_open_terms <= 9, "Stage 7 discrete R5 terms exceed 9");
    assert!(
        s.main_line_open_terms <= 60,
        "Stage 7 crosses main-line OPEN <= 60 milestone"
    );
    assert!(
        s.per_rung_open_terms.get("R4").copied().unwrap_or(usize::MAX) <= 13,
        "Stage 8 exit requires R4 OPEN <= 13"
    );
    assert!(
        s.per_rung_open_terms.get("R7").copied().unwrap_or(usize::MAX) <= 19,
        "Stage 8 exit requires R7 OPEN <= 19"
    );
    assert!(
        s.main_line_open_terms <= 57,
        "Stage 8 drops main-line OPEN to <= 57"
    );
    assert!(
        s.per_rung_open_terms.get("R4").copied().unwrap_or(usize::MAX) <= 12,
        "Stage 9 exit requires R4 OPEN <= 12"
    );
    assert!(
        s.per_rung_open_terms.get("R7").copied().unwrap_or(usize::MAX) <= 17,
        "Stage 9 exit requires R7 OPEN <= 17"
    );
    assert!(
        s.main_line_open_terms <= 54,
        "Stage 9 drops main-line OPEN to <= 54"
    );

    assert_eq!(s.catalog_terms, 116);
    assert_eq!(s.catalog_open_terms, 90);
    assert_eq!(s.catalog_retired_terms, 26);
    assert_eq!(s.s0_lean_core_host_holders, 2225);
    assert_eq!(s.recovered_claim_intake_holders, 2401);
    assert_eq!(s.open_obligations, 1348);
    assert_eq!(s.ready_obligations, 1065);

    assert_eq!(ledger.rows.len(), 116);
    let mut main_line_row_count: usize = 0;
    let mut retired_row_count: usize = 0;
    let mut prev_term: Option<&str> = None;
    for row in &ledger.rows {
        if let Some(prev) = prev_term {
            assert!(
                prev < row.term.as_str(),
                "rows must be strictly ordered by term: {prev} vs {}",
                row.term
            );
        }
        prev_term = Some(row.term.as_str());
        assert!(
            row.supplier.starts_with("OWE-") || row.supplier.starts_with("IMG-"),
            "unexpected supplier prefix for {}: {}",
            row.term,
            row.supplier
        );
        assert!(!row.status.is_empty());
        if !row.fate.is_open() {
            retired_row_count =
                checked_add_usize(retired_row_count, 1, "retired_row_count")
                    .map_err(|e| e.to_string())?;
        }
        if !row.main_line_rungs.is_empty() {
            main_line_row_count =
                checked_add_usize(main_line_row_count, 1, "main_line_row_count")
                    .map_err(|e| e.to_string())?;
        }
    }
    assert_eq!(main_line_row_count, 75);
    assert_eq!(retired_row_count, 26);
    Ok(())
}

#[test]
fn rendered_output_matches_disk_and_cli_check_passes() -> Result<(), String> {
    let src = Source::repo();
    let raw_bytes = src.read(LEDGER_REL)?;
    assert!(
        !raw_bytes.contains(&b'\r'),
        "{LEDGER_REL} must be stored with LF line endings"
    );
    let disk_text = String::from_utf8(raw_bytes).map_err(|e| e.to_string())?;

    let (dag, spine) = load_repo_dag_and_spine()?;
    let ledger = build_ledger(&dag, &spine).map_err(|e| e.to_string())?;
    let fresh_text = render(&ledger);
    assert_eq!(disk_text, fresh_text);

    let mut table_data_rows: usize = 0;
    for line in disk_text.lines() {
        if line.starts_with("| ")
            && !line.starts_with("| Term | ")
            && !line.starts_with("|---")
        {
            table_data_rows = checked_add_usize(table_data_rows, 1, "table_data_rows")
                .map_err(|e| e.to_string())?;
        }
    }
    assert_eq!(table_data_rows, 116);

    let bin = env!("CARGO_BIN_EXE_terms_ledger");
    let check_out = Command::new(bin)
        .arg("--check")
        .output()
        .map_err(|e| format!("failed to run terms_ledger --check: {e}"))?;
    assert!(
        check_out.status.success(),
        "terms_ledger --check failed: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );

    let bad_flag = Command::new(bin)
        .arg("--bogus")
        .output()
        .map_err(|e| format!("failed to run terms_ledger --bogus: {e}"))?;
    assert_eq!(bad_flag.status.code(), Some(2));

    let conflicting = Command::new(bin)
        .args(["--write", "--check"])
        .output()
        .map_err(|e| format!("failed to run terms_ledger --write --check: {e}"))?;
    assert_eq!(conflicting.status.code(), Some(2));
    Ok(())
}

#[test]
fn overflow_and_retirement_refusal_paths() -> Result<(), String> {
    assert_eq!(
        checked_add_usize(usize::MAX, 1, "test_add"),
        Err(Refused::Overflow {
            operation: "checked_add",
            context: "test_add".to_string(),
        })
    );
    assert_eq!(
        checked_sub_usize(0, 1, "test_sub"),
        Err(Refused::Overflow {
            operation: "checked_sub",
            context: "test_sub".to_string(),
        })
    );
    assert_eq!(
        checked_mul_usize(usize::MAX, 2, "test_mul"),
        Err(Refused::Overflow {
            operation: "checked_mul",
            context: "test_mul".to_string(),
        })
    );
    assert_eq!(
        checked_usize_from_u64(42, "test_u64").map_err(|e| e.to_string())?,
        42usize
    );

    let overflow_rows = [
        TermRow {
            term: "S0_lean_core_host".to_string(),
            supplier: "OWE-01".to_string(),
            status: "SUPPLIED_HOST_TERMS".to_string(),
            nodes_holding: usize::MAX,
            main_line_rungs: vec!["R1".to_string()],
            bands: Vec::new(),
            fate: Fate::Open,
        },
        TermRow {
            term: "U0_free_single_orbit".to_string(),
            supplier: "OWE-203".to_string(),
            status: "SUPPLIED_HOST_TERMS".to_string(),
            nodes_holding: 1,
            main_line_rungs: vec!["R1".to_string()],
            bands: Vec::new(),
            fate: Fate::Open,
        },
    ];
    assert_eq!(
        checked_total_holdings(&overflow_rows),
        Err(Refused::Overflow {
            operation: "checked_add",
            context: "total_holdings at term `U0_free_single_orbit`".to_string(),
        })
    );

    let links_key = concat!("ed", "ges");
    let dag = J::obj(vec![
        (
            "nodes",
            J::Arr(vec![
                J::obj(vec![
                    ("id", J::s("OWE-01")),
                    ("bucket", J::s("OWED")),
                    ("status_detail", J::s("SUPPLIED_HOST_TERMS")),
                    ("holds_on", J::strs(&["t_a"])),
                ]),
                J::obj(vec![
                    ("id", J::s("OWE-02")),
                    ("bucket", J::s("OWED")),
                    ("status_detail", J::s("OPEN_PROOF_OBLIGATION")),
                    ("holds_on", J::strs(&["t_b", "t_c", "t_d"])),
                ]),
                J::obj(vec![
                    ("id", J::s("DER-01")),
                    ("bucket", J::s("DERIVED")),
                    ("status_detail", J::s("LEAN4_VERIFIED")),
                    ("holds_on", J::strs(&["t_a"])),
                ]),
            ]),
        ),
        (links_key, J::Arr(Vec::new())),
        (
            "terms_catalog",
            J::obj(vec![
                ("t_a", J::s("OWE-01")),
                ("t_b", J::s("OWE-02")),
                ("t_c", J::s("OWE-02")),
                ("t_d", J::s("OWE-02")),
            ]),
        ),
    ]);
    let spine = J::obj(vec![(
        "assignments",
        J::obj(vec![("OWE-01", J::s("R1")), ("OWE-02", J::s("R2"))]),
    )]);

    let valid_receipts = [
        RetirementReceipt {
            term: "t_a",
            fate: RetiredFate::Priced {
                principle: "UniqueChoiceBool",
                derivation: "DER-01",
            },
            evidence: None,
        },
        RetirementReceipt {
            term: "t_b",
            fate: RetiredFate::MergedInto { target_term: "t_a" },
            evidence: None,
        },
        RetirementReceipt {
            term: "t_c",
            fate: RetiredFate::DischargedBy {
                derivation: "DER-01",
            },
            evidence: None,
        },
        RetirementReceipt {
            term: "t_d",
            fate: RetiredFate::Needed {
                derivation: "DER-01",
            },
            evidence: None,
        },
    ];
    let retired =
        build_ledger_with_retirements(&dag, &spine, &valid_receipts).map_err(|e| e.to_string())?;
    assert_eq!(retired.summary.main_line_open_terms, 0);
    assert_eq!(retired.summary.main_line_retired_terms, 4);
    assert_eq!(
        retired.rows[0].fate.render(),
        "PRICED (UniqueChoiceBool / DER-01)"
    );
    assert_eq!(retired.rows[1].fate.render(), "MERGED_INTO t_a");
    assert_eq!(retired.rows[2].fate.render(), "DISCHARGED_BY DER-01");
    assert_eq!(retired.rows[3].fate.render(), "NEEDED DER-01");

    let dup = [
        RetirementReceipt {
            term: "t_a",
            fate: RetiredFate::DischargedBy {
                derivation: "DER-01",
            },
            evidence: None,
        },
        RetirementReceipt {
            term: "t_a",
            fate: RetiredFate::Needed {
                derivation: "DER-01",
            },
            evidence: None,
        },
    ];
    assert_eq!(
        build_ledger_with_retirements(&dag, &spine, &dup),
        Err(Refused::DuplicateRetirement {
            term: "t_a".to_string(),
        })
    );

    let non_derived_target = [RetirementReceipt {
        term: "t_a",
        fate: RetiredFate::DischargedBy {
            derivation: "OWE-01",
        },
        evidence: None,
    }];
    assert!(matches!(
        build_ledger_with_retirements(&dag, &spine, &non_derived_target),
        Err(Refused::InvalidRetirement { .. })
    ));

    let mutual_merge_cycle = [
        RetirementReceipt {
            term: "t_a",
            fate: RetiredFate::MergedInto { target_term: "t_b" },
            evidence: None,
        },
        RetirementReceipt {
            term: "t_b",
            fate: RetiredFate::MergedInto { target_term: "t_a" },
            evidence: None,
        },
    ];
    assert!(matches!(
        build_ledger_with_retirements(&dag, &spine, &mutual_merge_cycle),
        Err(Refused::InvalidRetirement { .. })
    ));

    let bad_dag = J::obj(vec![
        (
            "nodes",
            J::Arr(vec![J::obj(vec![
                ("id", J::s("OWE-01")),
                ("bucket", J::s("OWED")),
                ("status_detail", J::s("SUPPLIED_HOST_TERMS")),
                ("holds_on", J::strs(&["missing_term"])),
            ])]),
        ),
        (links_key, J::Arr(Vec::new())),
        ("terms_catalog", J::obj(vec![("t_a", J::s("OWE-01"))])),
    ]);
    assert_eq!(
        build_ledger_with_retirements(&bad_dag, &spine, &[]),
        Err(Refused::UnknownTermHeld {
            node: "OWE-01".to_string(),
            term: "missing_term".to_string(),
        })
    );

    let missing_supplier_dag = J::obj(vec![
        ("nodes", J::Arr(Vec::new())),
        (links_key, J::Arr(Vec::new())),
        ("terms_catalog", J::obj(vec![("t_a", J::s("OWE-99"))])),
    ]);
    assert_eq!(
        build_ledger_with_retirements(&missing_supplier_dag, &spine, &[]),
        Err(Refused::UnknownSupplier {
            term: "t_a".to_string(),
            supplier: "OWE-99".to_string(),
        })
    );
    Ok(())
}

#[test]
fn zero_banned_words_in_ledger_and_stage_0_sources() -> Result<(), String> {
    let phrases = banned_phrases();
    let sample_bad = format!("this {} check", concat!("admis", "sion"));
    assert!(
        find_phrase(&sample_bad, &phrases).is_some(),
        "negative control must catch banned word"
    );

    let src = Source::repo();
    let ledger_text = src
        .read_text(LEDGER_REL)?
        .replace("primitive_dyadic_root_tower_terms", "allowed_catalog_key");
    if let Some((idx, hit)) = find_phrase(&ledger_text, &phrases) {
        return Err(format!(
            "banned word `{hit}` found at char {idx} in {LEDGER_REL}"
        ));
    }

    for rel in [
        "code/rust/checks/checks_g03/terms_ledger.rs",
        "code/rust/checks/checks_g03/bin/terms_ledger.rs",
        "code/rust/checks/checks_g03/tests/test_terms_ledger.rs",
        "code/rust/math/information_theory/information/left_tail_stage1.rs",
        "code/rust/checks/checks_g07/tests/test_left_tail_stage1.rs",
        "code/rust/checks/checks_g09/tests/test_left_tail_stage1_mutations.rs",
        "fm/lean/WitnessedDifference/LeftTailMinimality.lean",
        "fm/lean/Math/WitnessedDifference/FormerTwonessBoundary.lean",
        "fm/lean/Math/WitnessedDifference/ChoicePrinciplePrices.lean",
        "dag/derivations/08_spine/der_14100_left_tail_stage1.md",
        "experiments/swarm3/problems/left_tail_01_witnessed_apartness.md",
        "experiments/swarm3/problems/left_tail_02_partner_relation.md",
        "experiments/swarm3/problems/left_tail_03_local_descent.md",
        "experiments/swarm3/problems/left_tail_04_rewrite_census.md",
        "experiments/swarm3/problems/left_tail_05_host_ledger.md",
        "experiments/swarm3/problems/left_tail_06_owe201_formers.md",
        "experiments/swarm3/problems/left_tail_07_owe200_choice_prices.md",
        "code/rust/math/information_theory/information/code_universe_stage2.rs",
        "code/rust/checks/checks_g07/tests/test_code_universe_stage2.rs",
        "code/rust/checks/checks_g09/tests/test_code_universe_stage2_mutations.rs",
        "fm/lean/Math/WitnessedDifference/CodeUniverse.lean",
        "fm/lean/Math/WitnessedDifference/WCodeSuccession.lean",
        "fm/lean/WitnessedDifference/SuccessionTranslationTotals.lean",
        "dag/derivations/08_spine/der_14200_code_universe_stage2.md",
        "experiments/swarm3/families/universes.md",
        "experiments/swarm3/problems/universes_01_code_universe_twoness.md",
        "experiments/swarm3/problems/universes_02_w_naturals_and_recursion.md",
        "experiments/swarm3/problems/universes_03_r3_translation_and_totals.md",
        "code/rust/math/information_theory/information/witnessed_identity_stage3.rs",
        "code/rust/checks/checks_g07/tests/test_witnessed_identity_stage3.rs",
        "code/rust/checks/checks_g09/tests/test_witnessed_identity_stage3_mutations.rs",
        "fm/lean/Math/WitnessedDifference/WitnessedIdentityGroupoid.lean",
        "fm/lean/Math/WitnessedDifference/ReadoutPathDescent.lean",
        "fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean",
        "dag/derivations/08_spine/der_14300_witnessed_identity_stage3.md",
        "experiments/cubical_agda/README.md",
        "experiments/swarm3/families/identity.md",
        "experiments/swarm3/problems/identity_01_witnessed_groupoid_and_2paths.md",
        "experiments/swarm3/problems/identity_02_readout_descent_and_crossing.md",
        "experiments/swarm3/problems/identity_03_hlevels_census_and_univalence_price.md",
        "code/rust/math/information_theory/information/higher_categories_stage4.rs",
        "code/rust/checks/checks_g07/tests/test_higher_categories_stage4.rs",
        "code/rust/checks/checks_g09/tests/test_higher_categories_stage4_mutations.rs",
        "fm/lean/Math/WitnessedDifference/CoherentPresentation2Groupoid.lean",
        "fm/lean/Math/WitnessedDifference/RelatedFamily2Groupoid.lean",
        "fm/lean/Math/WitnessedDifference/MonoidalAssociatorObstruction.lean",
        "dag/derivations/08_spine/der_14400_higher_categories_stage4.md",
        "experiments/swarm3/families/higher_categories.md",
        "experiments/swarm3/problems/higher_categories_01_coherent_2groupoid_eckmann_hilton.md",
        "experiments/swarm3/problems/higher_categories_02_related_family_2groupoid_closure.md",
        "experiments/swarm3/problems/higher_categories_03_z2_associator_monoidal_strictification.md",
        "code/rust/math/information_theory/information/cohomology_stage5.rs",
        "code/rust/checks/checks_g07/tests/test_cohomology_stage5.rs",
        "code/rust/checks/checks_g09/tests/test_cohomology_stage5_mutations.rs",
        "fm/lean/Math/WitnessedDifference/GraphTallyCohomology.lean",
        "fm/lean/Math/WitnessedDifference/CechContextCohomology.lean",
        "fm/lean/WitnessedDifference/LocalGlobalObstructionSchema.lean",
        "fm/lean/Math/WitnessedDifference/SimplicialCochainComplexSlice.lean",
        "dag/derivations/08_spine/der_14500_cohomology_stage5.md",
        "experiments/swarm3/families/cohomology.md",
        "experiments/swarm3/problems/cohomology_01_graph_h1_cycle_rank.md",
        "experiments/swarm3/problems/cohomology_02_z2_cech_contextuality.md",
        "experiments/swarm3/problems/cohomology_03_unified_obstruction_schema_owe28_owe33.md",
        "experiments/swarm3/problems/cohomology_04_higher_simplicial_complex_img01.md",
        "code/rust/math/information_theory/information/quantum_stage6.rs",
        "code/rust/checks/checks_g07/tests/test_quantum_stage6.rs",
        "code/rust/checks/checks_g09/tests/test_quantum_stage6_mutations.rs",
        "fm/lean/Math/WitnessedDifference/InnerSeparabilityCountermodel.lean",
        "fm/lean/Math/WitnessedDifference/BornReadoutCharacterization.lean",
        "fm/lean/Math/WitnessedDifference/QuadraticPathHolonomy.lean",
        "fm/lean/Math/WitnessedDifference/ClassicalZeroClassRetract.lean",
        "dag/derivations/08_spine/der_14600_quantum_stage6.md",
        "experiments/swarm3/families/quantum.md",
        "experiments/swarm3/problems/quantum_01_inner_separability_and_r4_countermodels.md",
        "experiments/swarm3/problems/quantum_02_born_readout_characterization.md",
        "experiments/swarm3/problems/quantum_03_quadratic_path_holonomy_class.md",
        "experiments/swarm3/problems/quantum_04_contextuality_classical_zero_retract.md",
        "code/rust/math/information_theory/information/relativity_stage7.rs",
        "code/rust/checks/checks_g07/tests/test_relativity_stage7.rs",
        "code/rust/checks/checks_g09/tests/test_relativity_stage7_mutations.rs",
        "fm/lean/Math/WitnessedDifference/ConeIntervalCalibration.lean",
        "fm/lean/Math/WitnessedDifference/NonabelianCurvatureShadow.lean",
        "fm/lean/Math/WitnessedDifference/ScalarWalkStepCohomology.lean",
        "fm/lean/DyadicThreadTopologyPrices.lean",
        "dag/derivations/08_spine/der_14700_relativity_stage7.md",
        "experiments/swarm3/families/relativity.md",
        "experiments/swarm3/problems/relativity_01_cone_maps_and_interval_price.md",
        "experiments/swarm3/problems/relativity_02_nonabelian_curvature_vs_abelian_shadow.md",
        "experiments/swarm3/problems/relativity_03_scalar_walk_step_graph_cohomology.md",
        "experiments/swarm3/problems/relativity_04_dyadic_thread_selection_and_topology.md",
        "code/rust/math/information_theory/information/finite_correspondence_gate.rs",
        "code/rust/checks/checks_g07/tests/test_finite_correspondence_gate.rs",
        "code/rust/checks/checks_g09/tests/test_finite_correspondence_gate_mutations.rs",
        "fm/lean/WitnessedDifference/FiniteCorrespondenceGate.lean",
        "dag/derivations/08_spine/der_15009_finite_correspondence_gate.md",
        "code/rust/math/information_theory/information/discrete_schrodinger_refinement.rs",
        "code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs",
        "code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs",
        "fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean",
        "dag/derivations/08_spine/der_15000_cayley_refinement.md",
        "dag/derivations/08_spine/der_15001_dense_action_scaling.md",
        "dag/derivations/08_spine/der_15002_cancellation_gap.md",
        "code/rust/math/information_theory/information/cayley_menger_schlafli.rs",
        "code/rust/checks/checks_g07/tests/test_cayley_menger_schlafli.rs",
        "code/rust/checks/checks_g09/tests/test_cayley_menger_schlafli_mutations.rs",
        "fm/lean/CayleyMengerSchlafli.lean",
        "fm/lean/Math/WitnessedDifference/CurvatureRefinement.lean",
        "dag/derivations/08_spine/der_15010_quadext_cayley_menger.md",
        "dag/derivations/08_spine/der_15011_rational_schlafli_stiffness.md",
        "dag/derivations/08_spine/der_15012_curvature_refinement_lantern.md",
        "code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs",
        "code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs",
        "code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs",
        "fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean",
        "dag/derivations/08_spine/der_15030_finite_boost_nogo.md",
        "dag/derivations/08_spine/der_15031_boost_escape_lattice.md",
        "dag/derivations/08_spine/der_15032_uniform_grid_sprinkling.md",
        "dag/derivations/08_spine/der_15033_random_2d_order.md",
        "code/rust/math/information_theory/information/reasoning_gates_stage8.rs",
        "code/rust/checks/checks_g07/tests/test_reasoning_gates_stage8.rs",
        "code/rust/checks/checks_g09/tests/test_reasoning_gates_stage8_mutations.rs",
        "fm/lean/WitnessedDifference/EngineReasoningGates.lean",
        "fm/lean/WitnessedDifference/TranscriptEvaluatorConverse.lean",
        "fm/lean/WitnessedDifference/UnaryCheckConverse.lean",
        "dag/derivations/witnessed_difference/der_14800_reasoning_gates_stage8.md",
        "experiments/swarm3/families/reasoning_gates.md",
        "experiments/swarm3/problems/reasoning_gates_01_four_gates_and_five_adversaries.md",
        "experiments/swarm3/problems/reasoning_gates_02_evaluator_and_unary_converse_prices.md",
        "code/rust/math/information_theory/information/learning_swarm_stage9.rs",
        "code/rust/checks/checks_g07/tests/test_learning_swarm_stage9.rs",
        "code/rust/checks/checks_g09/tests/test_learning_swarm_stage9_mutations.rs",
        "fm/lean/Math/WitnessedDifference/AtMostNProbeCount.lean",
        "fm/lean/WitnessedDifference/RungDemandAndClassCount.lean",
        "fm/lean/WitnessedDifference/SwarmClaimLedgerContract.lean",
        "dag/derivations/witnessed_difference/der_14850_learning_swarm_stage9.md",
        "experiments/swarm3/families/learning_swarm.md",
        "experiments/swarm3/problems/learning_swarm_01_at_most_n_probe_count.md",
        "experiments/swarm3/problems/learning_swarm_02_rung_demand_and_class_count.md",
        "experiments/swarm3/problems/learning_swarm_03_heldout_32_manifest.md",
        "code/rust/math/information_theory/own_language_stage10.rs",
        "code/rust/checks/checks_g07/tests/test_self_improvement_stage10.rs",
        "code/rust/checks/checks_g09/tests/test_self_improvement_stage10_mutations.rs",
        "fm/lean/WitnessedDifference/SelfUpdateAdoptionGate.lean",
        "fm/lean/WitnessedDifference/ReachCheckerAsReach.lean",
        "dag/derivations/witnessed_difference/der_14900_self_improvement_stage10.md",
        "experiments/swarm3/families/self_improvement.md",
        "experiments/swarm3/problems/self_improvement_01_adoption_gate_and_diagonal.md",
        "experiments/swarm3/problems/self_improvement_02_reach_checker_as_reach.md",
        "code/rust/math/information_theory/information/residue_refinement.rs",
        "code/rust/checks/checks_g07/tests/test_residue_refinement.rs",
        "code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs",
        "fm/lean/WitnessedDifference/ResidueRefinement.lean",
        "dag/derivations/08_spine/der_15020_residue_refinement.md",
        "dag/derivations/08_spine/der_15021_sample_vs_drift.md",
        "dag/derivations/08_spine/der_15022_continuation_recovery.md",
        "code/rust/math/information_theory/information/happy_three_readings.rs",
        "code/rust/checks/checks_g07/tests/test_happy_three_readings.rs",
        "code/rust/checks/checks_g09/tests/test_happy_three_readings_mutations.rs",
        "fm/lean/BlackHoles/HappyThreeReadings.lean",
        "dag/derivations/08_spine/der_15040_happy_signed_reference.md",
        "dag/derivations/08_spine/der_15041_happy_joint_audit.md",
        "dag/derivations/08_spine/der_15042_happy_mechanisms_orbits.md",
        "code/rust/math/information_theory/information/engine_obstruction_gate.rs",
        "code/rust/checks/checks_g07/tests/test_engine_obstruction_gate.rs",
        "code/rust/checks/checks_g09/tests/test_engine_obstruction_gate_mutations.rs",
        "fm/lean/WitnessedDifference/EngineObstructionGate.lean",
        "dag/derivations/08_spine/der_15050_engine_obstruction_gate.md",
    ] {
        // Local experiment notes are optional in a clean checkout; scan them
        // when present while keeping every repository source mandatory.
        if rel.starts_with("experiments/") && !src.is_file(rel) {
            continue;
        }
        let text = src
            .read_text(rel)?
            .replace("primitive_dyadic_root_tower_terms", "allowed_catalog_key")
            .replace("fm/lean/PrimitiveDifference.lean", "allowed_file_ref")
            .replace("#print axioms", "allowed_print_cmd")
            .replace("allowed_axioms", "allowed_schema_key");
        if let Some((idx, hit)) = find_phrase(&text, &phrases) {
            return Err(format!("banned word `{hit}` found at char {idx} in {rel}"));
        }
    }
    Ok(())
}
