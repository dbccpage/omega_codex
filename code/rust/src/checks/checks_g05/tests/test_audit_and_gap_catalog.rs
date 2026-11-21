#![cfg(feature = "grp_d")]
//! Tests for `audit_wdp_derivation_papers` and `generate_test_gap_catalog`.
//!
//! The audit tests are the paper audit and its three negative controls from
//! tests/test_derivation_dag.py (`test_wdp_derivation_papers_audit_and_negative_controls`).
//! The Python repository had no test of the gap catalog generator; the ones here pin the
//! pieces that decide what counts as a missing test.

use checks_g05::audit_wdp_derivation_papers as audit;
use checks_g05::jsonw::J;
use checks_g05::jsonx;
use checks_g05::test_gap_catalog as cat;
use std::collections::BTreeSet;

fn root() -> std::path::PathBuf {
    codex_check_common::repo_root()
}

/// Replace the whole line that starts with `prefix` (after indentation) by `line`.
fn replace_line(text: &str, prefix: &str, line: &str) -> String {
    let mut hit = false;
    let out: Vec<String> = text
        .split('\n')
        .map(|l| {
            if !hit && l.trim_start().starts_with(prefix) {
                hit = true;
                line.to_string()
            } else {
                l.to_string()
            }
        })
        .collect();
    assert!(hit, "no line starts with {prefix}");
    out.join("\n")
}

fn frontmatter_value(text: &str, key: &str) -> Option<String> {
    text.split('\n').find_map(|l| l.trim_start().strip_prefix(key)).map(|v| v.trim().trim_matches('"').to_string())
}

#[test]
fn wdp_derivation_papers_audit_and_negative_controls() {
    let root = root();
    let (code, report) = audit::audit_papers(&root);
    assert_eq!(code, 0, "{report}");
    assert!(report.contains("AUDIT PASSED:"));

    let dag = jsonx::parse_file(&root.join("dag/derivation_dag.json")).unwrap();
    let by_id = audit::nodes_by_id(&dag);
    let run = |name: &str, text: &str| audit::audit_single_paper_text(name, text, &by_id, &root, &mut BTreeSet::new()).0;

    let name = "tfq_0702_witnessed_reasoning_horn_closure_completeness_and_soundness.md";
    let text = audit::read_text(&root.join("dag/derivations/06_wdp").join(name)).unwrap();
    assert!(run(name, &text).is_empty());

    // Negative control 1: a generic core oracle on a non-core module must be rejected.
    // The paper names its oracle with either key; the control uses the core of the same kernel.
    let (key, core) = match frontmatter_value(&text, "rust_oracle:") {
        Some(_) => ("rust_oracle:", audit::WDP_CORE_ORACLES[1]),
        None => ("python_oracle:", audit::WDP_CORE_ORACLES[0]),
    };
    let bad_fallback = replace_line(&text, key, &format!("{key} \"{core}\""));
    let errs = run(name, &bad_fallback);
    assert!(errs.iter().any(|e| e.contains("Generic fallback")), "expected generic fallback error, got {errs:?}");

    // Negative control 2: a unit test file that does not reference the oracle must be rejected.
    let unit = frontmatter_value(&text, "unit:").unwrap();
    let other_unit =
        if unit.starts_with("code/python/") { "code/python/tests/unit/test_po_core_unit.py" } else { "code/rust/tests/port/po.rs" };
    let bad_unit = replace_line(&text, "unit:", &format!("  unit: \"{other_unit}\""));
    let errs = run(name, &bad_unit);
    assert!(
        errs.iter().any(|e| e.contains("does not import or reference declared oracle")),
        "expected unit-to-oracle reference error, got {errs:?}"
    );

    // Negative control 3: DER-20 (no Lean module in the DAG) claiming a Lean module must be rejected.
    let der20 = "der_20_evidence_seed_audit_baseline.md";
    let der20_text = audit::read_text(&root.join("dag/derivations/01_pregenesis").join(der20)).unwrap();
    let from = "lean_module: \"NONE\"\nlean_theorems: []";
    assert!(der20_text.contains(from));
    let bad = der20_text.replace(from, "lean_module: \"WitnessedDifference.Core\"\nlean_theorems:\n  - \"WitnessedDifference.Carrier\"");
    let errs = run(der20, &bad);
    assert!(errs.iter().any(|e| e.contains("lean_module=null")), "expected lean_module=null error, got {errs:?}");

    // The local oracle inventory includes DER-340 even though its external comparison is accepted.
    assert!(report.contains("Oracle gaps (no Rust check yet): 28\n"), "{report}");
    assert_eq!(report.matches("  [GAP] ").count(), 28, "{report}");
    assert!(report.contains("[GAP] der_340_priced_observation.md: OBL-04 is closed for the declared finite scope"), "{report}");
    let gap = "der_31_wdp_generative_history_compression.md";
    let gap_text = audit::read_text(&root.join("dag/derivations/06_wdp").join(gap)).unwrap();
    assert!(audit::oracle_gap_reason(&gap_text).is_some());
    assert!(run(gap, &gap_text).is_empty());

    // Negative control 4: a gap without a reason must be rejected.
    let no_reason = replace_line(&gap_text, "rust_oracle_gap:", "rust_oracle_gap: \"\"");
    let errs = run(gap, &no_reason);
    assert!(errs.iter().any(|e| e.contains("needs a non-empty rust_oracle_gap reason")), "got {errs:?}");
    let missing_reason = replace_line(&gap_text, "rust_oracle_gap:", "");
    let errs = run(gap, &missing_reason);
    assert!(errs.iter().any(|e| e.contains("needs a non-empty rust_oracle_gap reason")), "got {errs:?}");

    // Negative control 5: an oracle that is not on disk is still an error (no silent gap).
    let vanished = replace_line(&gap_text, "rust_oracle:", "rust_oracle: \"code/rust/src/wdp/no_such_module.rs\"");
    let errs = run(gap, &vanished);
    assert!(errs.iter().any(|e| e.contains("file not found on disk")), "got {errs:?}");
}

#[test]
fn audit_structure_and_hygiene_controls() {
    let root = root();
    let dag = jsonx::parse_file(&root.join("dag/derivation_dag.json")).unwrap();
    let by_id = audit::nodes_by_id(&dag);
    let run = |text: &str| audit::audit_single_paper_text("p.md", text, &by_id, &root, &mut BTreeSet::new()).0;

    let errs = run("no frontmatter here");
    assert_eq!(errs.iter().filter(|e| e.contains("Missing required section header")).count(), 4);
    assert!(errs.last().unwrap().contains("Missing YAML frontmatter"));

    let errs = run("---\nid: \"NOPE-1\"\ncode: \"X\"\nlean_module: \"NONE\"\n---\nThis proves it, Obviously.\n");
    assert!(errs.iter().any(|e| e.contains("Forbidden Claim Hygiene term 'proves'")));
    assert!(errs.iter().any(|e| e.contains("Forbidden Claim Hygiene term 'Obviously'")));
    assert!(errs.iter().any(|e| e.contains("Node id 'NOPE-1' not found")));

    assert_eq!(audit::forbidden_terms("improves, disprove, approved; mathematically verified. Universal"), ["mathematically verified", "Universal"]);
}

#[test]
fn unit_reference_rules_for_python_and_rust_oracles() {
    let tmp = checks_g05::claim_scope_receipts::TempDir::new("unitref").unwrap();
    let root = tmp.path();
    std::fs::write(root.join("u.rs"), "use omega_codex_kernels::wdp_standalone_calculi::*;\nuse k::wdp::obstruction;\n").unwrap();
    std::fs::write(root.join("u.py"), "from wdp.standalone_calculi import x\nimport wdp.obstruction\n").unwrap();
    let refs = |unit: &str, oracle: &str| audit::unit_test_references_oracle(unit, oracle, root);
    assert!(refs("u.rs", "code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs"));
    assert!(refs("u.rs", "code/rust/src/wdp/obstruction.rs"));
    assert!(!refs("u.rs", "code/rust/src/wdp/cochains.rs"));
    assert!(!refs("u.rs", "code/rust/src/po/caqd.rs"));
    assert!(refs("u.py", "code/python/src/wdp/standalone_calculi/witnessed_reasoning.py"));
    assert!(refs("u.py", "code/python/src/wdp/obstruction.py"));
    assert!(!refs("u.py", "code/python/src/wdp/cochains.py"));
    assert!(!refs("missing.py", "code/python/src/wdp/obstruction.py"));
}

// ---------------------------------------------------------------- gap catalog

fn s(x: &str) -> String {
    x.to_string()
}

#[test]
fn execution_only_items_are_not_missing_tests() {
    let checks = vec![s("tests/x.py"), s("scripts/x.py")];
    let items = vec![
        s("Full mutation suite execution via tests/x.py"),
        s("Add a new boundary test to tests/x.py and run it"),
        s("Integration tests running scripts/x.py against Lean fixtures"),
        s("Run something that names no registered check"),
    ];
    let (missing, existing) = cat::split_existing_execution_items(&items, &checks);
    assert_eq!(existing, vec![cat::Existing { item: items[0].clone(), checks: vec![s("tests/x.py")] }]);
    assert_eq!(missing, items[1..].to_vec());
    assert!(cat::is_execution_only("RUNS tests/x.py", &[s("tests/x.py")]));
    assert!(!cat::is_execution_only("mentions tests/x.py only", &[s("tests/x.py")]));
}

#[test]
fn execution_evidence_reads_gated_status() {
    let audit_node = jsonx::parse(
        r#"{"facets": {"mechanization": {"gated_checks": [
            {"check": "tests/g.py", "status": "MUTATION_EXECUTION_VERIFIED"},
            {"check": "tests/h.py", "status": "SKIPPED"},
            {"check": "tests/other.py", "status": "SKIPPED"}]}}}"#,
    )
    .unwrap();
    let checks = vec![s("tests/g.py"), s("tests/h.py"), s("tests/u.py")];
    let existing = vec![cat::Existing { item: s("run tests/g.py and tests/u.py"), checks: vec![s("tests/g.py"), s("tests/u.py")] }];
    let rows = cat::execution_evidence(&existing, &audit_node, &checks);
    let view: Vec<(String, String, bool)> = rows
        .iter()
        .map(|r| (r.g("check").text().to_string(), r.g("execution_status").text().to_string(), r.g("sufficient") == &J::Bool(true)))
        .collect();
    assert_eq!(
        view,
        vec![
            (s("tests/g.py"), s("MUTATION_EXECUTION_VERIFIED"), true),
            (s("tests/u.py"), s("UNGATED_NOT_EXECUTED_BY_AUDIT"), false),
            // gated, registered on the node, named by no item: listed, and a skipped run is insufficient
            (s("tests/h.py"), s("SKIPPED"), false),
        ]
    );
}

#[test]
fn adversary_one_items_are_split_on_numbering() {
    assert_eq!(cat::parse_adv1_items("Unit: (1) a b; (2) c;  (3) d", "Unit"), ["a b", "c", "d"]);
    assert_eq!(cat::parse_adv1_items("unit:   only one (1) here", "Unit"), ["only one (1) here"]);
    assert_eq!(cat::parse_adv1_items("End-to-End: x", "End-to-End"), ["x"]);
    assert_eq!(cat::parse_adv1_items("", "Unit"), [""]);
}

#[test]
fn hygiene_percent_and_timestamp_helpers() {
    assert!(cat::assert_claim_hygiene("a plain sentence about improvement", "t").is_ok());
    let err = cat::assert_claim_hygiene("It Proves x; mathematically\n verifies y", "t").unwrap_err();
    assert!(err.contains("'Proves'") && err.contains("mathematically\\n verifies"), "{err}");
    assert_eq!(cat::percent(&J::i(404), &J::i(490)).unwrap(), "82.4");
    assert_eq!(cat::percent(&J::i(1), &J::i(8)).unwrap(), "12.5");
    assert_eq!(cat::percent(&J::i(1), &J::i(80)).unwrap(), "1.2"); // 1.25 rounds half to even
    assert_eq!(cat::percent(&J::i(3), &J::i(80)).unwrap(), "3.8"); // 3.75 rounds half to even
    assert!(cat::percent(&J::i(1), &J::i(0)).is_err());
    assert_eq!(cat::iso_from_unix(0, 0), "1970-01-01T00:00:00+00:00");
    assert_eq!(cat::iso_from_unix(1_783_814_400, 5), "2026-07-12T00:00:00.000005+00:00");
    assert_eq!(cat::iso_from_unix(951_782_399, 0), "2000-02-28T23:59:59+00:00");
}

#[test]
fn rust_modules_count_as_code_only_when_the_path_exists() {
    let root = root();
    let node = |paths: &[&str]| J::obj([("artifacts", J::obj([("rust_modules", J::arr(paths.iter().map(|p| J::s(*p))))]))]);
    assert!(cat::has_rust_modules(&node(&["code/rust/src/lib.rs"]), &root));
    assert!(cat::has_rust_modules(&node(&["code/rust/src/no_such_file.rs", "code/rust/src/lib.rs"]), &root));
    assert!(!cat::has_rust_modules(&node(&["code/rust/src/no_such_file.rs"]), &root));
    assert!(!cat::has_rust_modules(&node(&[]), &root));
    assert!(!cat::has_rust_modules(&J::obj([("artifacts", J::Obj(vec![]))]), &root));
}

#[test]
fn catalog_of_the_current_dag_is_consistent() {
    let root = root();
    let catalog = cat::synthesize_catalog(&root, "T").unwrap();
    let dag = jsonx::parse_file(&root.join("dag/derivation_dag.json")).unwrap();
    let nodes = catalog.g("nodes").as_obj().unwrap();
    let supplier = catalog.g("nodes").g("OWE-01");
    let stored = jsonx::parse_file(&root.join("dag/test_gap_catalog.json")).unwrap();
    assert_eq!(
        supplier.g("adversary_2_findings").g("integration_seams"),
        stored.g("nodes").g("OWE-01").g("adversary_2_findings").g("integration_seams"),
        "regeneration must preserve the reviewed edge counts"
    );
    assert_eq!(
        supplier.g("current_coverage").g("outgoing_edge_count").as_int().unwrap(),
        &dag.g("edges").items().iter().filter(|edge| edge.g("from").as_str() == Some("OWE-01")).count().into()
    );
    let census = catalog.g("census_summary");
    let n = |k: &str| census.g(k).as_int().unwrap().clone();
    assert_eq!(nodes.len(), dag.g("nodes").items().len());
    assert_eq!(n("total_nodes_audited"), nodes.len().into());
    let priced = catalog.g("nodes").g("DER-340").g("current_coverage");
    assert_eq!(priced.g("standalone_rust_mechanization"), &J::Bool(false));
    assert_eq!(priced.g("meta_validation_only"), &J::Bool(true));
    assert_eq!(n("perfected_nodes") + n("conditionally_perfected_nodes") + n("non_perfected_nodes"), nodes.len().into());
    let listed = |k: &str| -> usize { nodes.iter().map(|(_, e)| e.g(k).items().len()).sum() };
    assert_eq!(n("total_missing_unit_tests"), listed("missing_unit_tests").into());
    assert_eq!(n("total_missing_mutation_tests"), listed("missing_mutation_tests").into());
    assert_eq!(
        n("total_missing_test_items"),
        (listed("missing_unit_tests")
            + listed("missing_integration_tests")
            + listed("missing_end_to_end_tests")
            + listed("missing_mutation_tests"))
        .into()
    );
    assert_eq!(
        n("existing_tests_with_sufficient_execution_evidence") + n("existing_tests_with_insufficient_execution_evidence"),
        listed("existing_tests_execution_evidence").into()
    );
    // a node is never both standalone and meta-only, and a node with existing Rust modules is standalone
    for (dag_node, (id, e)) in dag.g("nodes").items().iter().zip(nodes) {
        let cov = e.g("current_coverage");
        let standalone = cov.g("standalone_rust_mechanization") == &J::Bool(true);
        assert!(!(standalone && cov.g("meta_validation_only") == &J::Bool(true)), "{id}");
        if cat::has_rust_modules(dag_node, &root) {
            assert!(standalone, "{id}");
        }
        for (field, endpoint) in [("incoming_edge_count", "to"), ("outgoing_edge_count", "from")] {
            let actual = dag.g("edges").items().iter()
                .filter(|edge| edge.g(endpoint).as_str() == Some(id.as_str())).count();
            assert_eq!(cov.g(field), &J::i(actual), "{id}: {field}");
        }
        if e.g("adversarial_review").as_str() == Some("PENDING") {
            assert_eq!(e.g("adversary_2_findings").g("mechanization_assessment").as_str(),
                Some("Independent adversarial assessment is pending; execution status is reported separately."));
        }
    }
    // Current F2 coverage counts three incoming edges despite the historical census.
    assert_eq!(catalog.g("nodes").g("DER-9127").g("current_coverage").g("incoming_edge_count"), &J::i(3));
    let md = cat::generate_markdown(&catalog).unwrap();
    assert!(md.starts_with(&format!("# Two-Person Adversarial Test Gap Catalog across {} Derivation DAG Nodes\n", nodes.len())));
    assert!(md.contains("## 4. Master Cross-Facet Synthesis Matrix"));
    assert!(cat::hygiene_violations(&md).is_empty());
}
