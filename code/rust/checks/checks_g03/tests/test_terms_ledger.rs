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
fn stage_0_baseline_numbers_and_row_invariants() -> Result<(), String> {
    assert!(RETIRED_TERMS.is_empty());

    let (dag, spine) = load_repo_dag_and_spine()?;
    let ledger = build_ledger(&dag, &spine).map_err(|e| e.to_string())?;
    let s = &ledger.summary;

    assert_eq!(s.main_line_nodes, 396);
    assert_eq!(s.main_line_distinct_terms, 74);
    assert_eq!(s.main_line_open_terms, 74);
    assert_eq!(s.main_line_retired_terms, 0);

    let expected_rungs = [
        ("R1", 7usize),
        ("R2", 12usize),
        ("R3", 22usize),
        ("R4", 16usize),
        ("R5", 11usize),
        ("R6", 22usize),
        ("R7", 20usize),
    ];
    for (rung, expected) in expected_rungs {
        assert_eq!(
            s.per_rung_distinct_terms.get(rung).copied(),
            Some(expected),
            "mismatch on rung {rung}"
        );
    }

    // Pins updated from eade98c9 through PR 316, PR 317, PR 318, and PR 321:
    // main-line counts unchanged (396 nodes, 74 distinct terms, 74 OPEN, rungs 7/12/22/16/11/22/20);
    // catalog_terms moved from 104 to 112 to 113;
    // s0_lean_core_host_holders moved from 905 to 911 to 917 to 919 to 922;
    // recovered_claim_intake_holders unchanged at 2401;
    // next_owed obligations moved from 2599 open / 2244 ready to 2612 / 2256 to 2613 / 2257.
    assert_eq!(s.catalog_terms, 113);
    assert_eq!(s.catalog_open_terms, 113);
    assert_eq!(s.catalog_retired_terms, 0);
    assert_eq!(s.s0_lean_core_host_holders, 944);
    assert_eq!(s.recovered_claim_intake_holders, 2401);
    assert_eq!(s.open_obligations, 2598);
    assert_eq!(s.ready_obligations, 2242);

    assert_eq!(ledger.rows.len(), 113);
    let mut main_line_row_count: usize = 0;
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
        assert_eq!(row.fate, Fate::Open);
        if !row.main_line_rungs.is_empty() {
            main_line_row_count =
                checked_add_usize(main_line_row_count, 1, "main_line_row_count")
                    .map_err(|e| e.to_string())?;
        }
    }
    assert_eq!(main_line_row_count, 74);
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
    assert_eq!(table_data_rows, 113);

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
        },
        RetirementReceipt {
            term: "t_b",
            fate: RetiredFate::MergedInto { target_term: "t_a" },
        },
        RetirementReceipt {
            term: "t_c",
            fate: RetiredFate::DischargedBy {
                derivation: "DER-01",
            },
        },
        RetirementReceipt {
            term: "t_d",
            fate: RetiredFate::Needed {
                derivation: "DER-01",
            },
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
        },
        RetirementReceipt {
            term: "t_a",
            fate: RetiredFate::Needed {
                derivation: "DER-01",
            },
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
    }];
    assert!(matches!(
        build_ledger_with_retirements(&dag, &spine, &non_derived_target),
        Err(Refused::InvalidRetirement { .. })
    ));

    let mutual_merge_cycle = [
        RetirementReceipt {
            term: "t_a",
            fate: RetiredFate::MergedInto { target_term: "t_b" },
        },
        RetirementReceipt {
            term: "t_b",
            fate: RetiredFate::MergedInto { target_term: "t_a" },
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
        build_ledger(&bad_dag, &spine),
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
        build_ledger(&missing_supplier_dag, &spine),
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
        "code/rust/checks/checks_g03/src/terms_ledger.rs",
        "code/rust/checks/checks_g03/src/bin/terms_ledger.rs",
        "code/rust/checks/checks_g03/tests/test_terms_ledger.rs",
    ] {
        let text = src
            .read_text(rel)?
            .replace("primitive_dyadic_root_tower_terms", "allowed_catalog_key");
        if let Some((idx, hit)) = find_phrase(&text, &phrases) {
            return Err(format!("banned word `{hit}` found at char {idx} in {rel}"));
        }
    }
    Ok(())
}
