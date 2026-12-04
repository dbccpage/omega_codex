//! Unit and negative-mutation tests for dag/derivation_dag.json and the DAG validator
//! (`checks_g03::validate`, the port of scripts/validate_derivation_dag.py).
//!
//! Ported from tests/test_derivation_dag.py. Each mutation must be refused with the
//! message fragment the Python test matched. Moved: the paper audit and its negative
//! controls are in tests/test_audit_and_gap_catalog.rs. Dropped:
//! `test_ci_workflow_runs_code_python_tests_and_rejects_failures`, which asserted that the
//! workflow runs `pytest code/python/tests` and that pytest fails on a failing Python
//! test; there is no Python left for it to speak about.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::validate::{check_node_id_references, validate_dag_data, Options, Summary};
use std::collections::HashSet;

fn canonical() -> J {
    J::parse(&Source::repo().read_text("dag/derivation_dag.json").unwrap()).unwrap()
}

fn validate(data: &J) -> Result<Summary, String> {
    validate_dag_data(data, &Source::repo(), Options::default())
}

fn list<'a>(holder: &'a mut J, key: &str) -> &'a mut Vec<J> {
    holder.get_mut(key).and_then(J::as_arr_mut).unwrap_or_else(|| panic!("no list {key}"))
}

fn node<'a>(data: &'a mut J, id: &str) -> &'a mut J {
    list(data, "nodes").iter_mut().find(|n| n.g("id").as_str() == Some(id)).unwrap_or_else(|| panic!("no node {id}"))
}

fn artifacts<'a>(data: &'a mut J, id: &str) -> &'a mut J {
    node(data, id).get_mut("artifacts").unwrap()
}

fn edge(from: &str, to: &str, kind: &str, note: &str) -> J {
    J::obj(vec![("from", J::s(from)), ("to", J::s(to)), ("kind", J::s(kind)), ("note", J::s(note))])
}

fn is_edge(e: &J, from: &str, to: &str) -> bool {
    e.g("from").as_str() == Some(from) && e.g("to").as_str() == Some(to)
}

/// The mutated DAG must be refused with a message that contains `expect`.
fn refused(mutate: impl FnOnce(&mut J), expect: &str) {
    let mut data = canonical();
    mutate(&mut data);
    let err = validate(&data).expect_err("the mutated DAG was accepted");
    assert!(err.contains(expect), "refused, but not with {expect:?}: {err}");
}

#[test]
fn canonical_dag_validates() {
    assert!(!Source::repo().path("docs").exists(), "root docs directory must be absent");
    let summary = validate(&canonical()).unwrap();
    assert!(summary.valid);
    assert_eq!(summary.total_nodes, 4796);
    assert_eq!(summary.total_edges, 11216);
    assert_eq!(summary.supplies_terms_edges, 4972);
    let counts: Vec<(&str, usize)> = summary.bucket_counts.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    assert_eq!(counts, vec![("DERIVED", 2095), ("IMAGINED", 10), ("OWED", 2691)]);
    assert_eq!(summary.lean_modules_verified, 967);
    assert_eq!(summary.total_lean_theorems, 23520);
}

#[test]
fn conditional_admission_results_leave_the_bridge_owed() {
    let mut dag = canonical();
    let obligation = node(&mut dag, "OWE-05");
    assert_eq!(obligation.g("bucket").as_str(), Some("OWED"));
    assert_eq!(obligation.g("status_detail").as_str(), Some("OPEN_PROOF_OBLIGATION"));
    assert!(obligation.g("artifacts").g("lean_file").as_str().is_none());

    let results = ["DER-9143", "DER-9148", "DER-9149", "DER-9150"];
    for id in results {
        let conditional = node(&mut dag, id);
        assert_eq!(conditional.g("bucket").as_str(), Some("DERIVED"));
        assert!(!conditional.g("holds_on").items().iter().any(|admission| {
            admission.as_str() == Some("pg_r_gap_diamond_to_root_terms")
        }));
    }
    let edges = dag.g("edges").items();
    for id in results {
        assert!(edges.iter().any(|edge| {
            is_edge(edge, id, "OWE-05") && edge.g("kind").as_str() == Some("motivates_bridge")
        }));
    }
}

#[test]
fn claim_hygiene_violations_fail_closed() {
    for bad_word in
        ["proves", "prove", "proved", "proving", "guarantees", "impossible", "universal", "obviously", "metaphysics", "ontology"]
    {
        refused(
            |d| list(d, "nodes")[0].set("statement", J::s(&format!("This node {bad_word} the result."))),
            "Claim Hygiene forbidden term",
        );
    }
}

#[test]
fn dangling_node_id_reference_in_statement_fails_closed() {
    refused(
        |d| {
            let n = node(d, "DER-19");
            let text = format!("{} Still tracked in OWE-11.", n.g("statement").as_str().unwrap());
            n.set("statement", J::s(&text));
        },
        "Dangling node reference 'OWE-11'",
    );
}

#[test]
fn three_digit_node_references_are_validated() {
    let data = canonical();
    let valid_ids: HashSet<String> = data.g("nodes").items().iter().map(|n| n.g("id").as_str().unwrap().to_string()).collect();
    check_node_id_references("Uses DER-100 and DER-113.", &valid_ids, "fixture").unwrap();
    for r in ["DER-999", "OWE-100", "IMG-100", "DER-1000"] {
        let err = check_node_id_references(&format!("Uses {r}."), &valid_ids, "fixture").expect_err(r);
        assert!(err.contains("Dangling node reference"), "{r}: {err}");
    }
    check_node_id_references("formerly DER-999", &valid_ids, "fixture").unwrap();
}

#[test]
fn missing_theorem_in_receipt_fails_closed() {
    refused(|d| list(artifacts(d, "DER-01"), "lean_theorems").push(J::s("nonexistent_theorem_xyz")), "not found in");
}

#[test]
fn unreferenced_theorem_in_module_fails_closed() {
    refused(
        |d| {
            list(artifacts(d, "DER-01"), "lean_theorems").remove(0);
        },
        "unreferenced theorem",
    );
}

#[test]
fn missing_research_map_ref_fails_closed() {
    refused(
        |d| {
            for n in list(d, "nodes").iter_mut() {
                let refs = list(n, "research_map_refs");
                refs.retain(|r| r.as_str() != Some("N21"));
                if refs.is_empty() {
                    refs.push(J::s("N22"));
                }
            }
        },
        "missing required research_map/OQ/RT references",
    );
}

#[test]
fn missing_artifact_files_fail_closed() {
    let cases = [
        ("lean_file", J::s("lean4/NonExistent.lean")),
        ("rust_checks", J::strs(&["code/rust/src/checks/checks_g05/tests/nonexistent_check.rs"])),
        ("doc_refs", J::strs(&["docs/nonexistent_doc.md"])),
    ];
    for (field, bad_val) in cases {
        refused(|d| artifacts(d, "DER-01").set(field, bad_val), "references missing");
    }
}

/// Reproducer: changing DER-01 lean_file to another existing Lean file must fail closed.
#[test]
fn wrong_existing_lean_file_fails_closed() {
    refused(
        |d| artifacts(d, "DER-01").set("lean_file", J::s("fm/lean/Studies/InternalMetatheory.lean")),
        "Lean source/receipt binding mismatch",
    );
}

#[test]
fn wrong_lean_module_fails_closed() {
    refused(
        |d| artifacts(d, "DER-01").set("lean_module", J::s("InternalMetatheory")),
        "lean_module 'InternalMetatheory' does not match 'PrimitiveDifference'",
    );
}

#[test]
fn missing_lean_module_fails_closed() {
    refused(
        |d| {
            artifacts(d, "DER-01").remove("lean_module");
        },
        "lean_module None does not match 'PrimitiveDifference'",
    );
}

#[test]
fn derived_without_s0_host_admission_fails_closed() {
    refused(
        |d| node(d, "DER-01").set("holds_on", J::strs(&["S1_off_diagonal_pair_witness"])),
        "DERIVED node DER-01 must declare 'S0_lean_core_host'",
    );
}

#[test]
fn derived_conditionally_without_bridge_provider_fails_closed() {
    refused(
        |d| {
            node(d, "DER-12").set(
                "holds_on",
                J::strs(&["S0_lean_core_host", "S4_retention_state_bit", "S5_additive_cost_target"]),
            );
            list(d, "edges")
                .retain(|e| !(is_edge(e, "OWE-12", "DER-12") && e.g("kind").as_str() == Some("supplies_terms")));
        },
        "DERIVED_CONDITIONALLY node DER-12 must depend on at least one OWED OPEN_PROOF_OBLIGATION",
    );
}

#[test]
fn price_requires_a_verified_theorem_of_the_named_derivation() {
    refused(
        |d| {
            node(d, "OWE-44").get_mut("price_evidence").unwrap()
                .set("lean_theorems", J::strs(&["unverified_locatedness"]));
        },
        "Priced obligation OWE-44 must be OWED and cite verified Lean theorems",
    );
}

/// Reproducer: removing all supplies_terms edges must fail closed.
#[test]
fn removing_all_supplies_terms_edges_fails_closed() {
    refused(
        |d| list(d, "edges").retain(|e| e.g("kind").as_str() != Some("supplies_terms")),
        "missing required 'supplies_terms' edge",
    );
}

/// Removing one required admission edge must fail even if an unrelated edge preserves the total edge count.
#[test]
fn removing_single_supplies_terms_edge_with_compensating_edge_fails_closed() {
    let before = canonical().g("edges").items().len();
    refused(
        |d| {
            let edges = list(d, "edges");
            edges.retain(|e| !(is_edge(e, "OWE-01", "DER-01") && e.g("kind").as_str() == Some("supplies_terms")));
            edges.push(edge("DER-01", "DER-05", "derives", "Unrelated compensating edge preserving total edge count."));
            assert_eq!(edges.len(), before);
        },
        "missing required 'supplies_terms' edge",
    );
}

#[test]
fn unresolved_admission_identifier_fails_closed() {
    refused(
        |d| list(node(d, "DER-01"), "holds_on").push(J::s("unknown_admission_xyz")),
        "unresolved admission identifier",
    );
}

#[test]
fn derived_node_without_executable_artifacts_fails_closed() {
    refused(
        |d| node(d, "DER-01").set("artifacts", J::obj(vec![("doc_refs", J::strs(&["dag/derivations/01_pregenesis/foundation_notes/research_map.md"]))])),
        "DERIVED node DER-01 must bind to",
    );
}

#[test]
fn bucket_count_mismatch_fails_closed() {
    refused(
        |d| d.get_mut("buckets").unwrap().get_mut("DERIVED").unwrap().set("count", J::int(999)),
        "Bucket count mismatch",
    );
}

#[test]
fn cycle_detection_fails_closed() {
    refused(
        |d| list(d, "edges").push(edge("DER-02", "DER-01", "derives", "Artificial reverse edge creating a cycle.")),
        "Cycle detected",
    );
}

#[test]
fn self_loop_and_duplicate_edge_fail_closed() {
    refused(|d| list(d, "edges").push(edge("DER-01", "DER-01", "derives", "Self loop.")), "Self-loop");
    refused(
        |d| {
            let first = list(d, "edges")[0].clone();
            list(d, "edges").push(first);
        },
        "Duplicate edge",
    );
}

#[test]
fn epistemic_ordering_violations_fail_closed() {
    refused(
        |d| list(d, "edges").push(edge("IMG-01", "DER-13", "extends_to", "Invalid dependency of derived node on imagined node.")),
        "Epistemic ordering violation",
    );
    refused(
        |d| list(d, "edges").push(edge("IMG-01", "OWE-09", "motivates_bridge", "Invalid dependency of owed node on imagined node.")),
        "Epistemic ordering violation",
    );
    refused(
        |d| {
            let e = list(d, "edges").iter_mut().find(|e| is_edge(e, "OWE-01", "DER-01")).unwrap();
            e.set("kind", J::s("derives"));
        },
        "must have kind 'supplies_terms'",
    );
}

#[test]
fn tfq_0609_conditional_short_time_bound_binding() {
    let mut data = canonical();
    let n = node(&mut data, "TFQ-0609");
    let theorems: Vec<&str> = n.g("lean_theorems").items().iter().filter_map(|t| t.as_str()).collect();
    for thm in [
        "short_time_two_site_defect_lower_bound",
        "short_time_two_site_defect_positive_window",
        "leibniz_correlation_second_deriv_bound",
        "hamiltonian_taylor_remainder_norm_bound",
        "hamiltonian_model_discharges_remainder_envelope",
        "hamiltonian_trace_defect_lower_bound",
        "hamiltonian_trace_defect_positive_window",
        "concrete_commutators_non_zero",
        "concrete_hamiltonian_defect_certified",
        "norm1_kron",
        "partialTrace_kron_unit_trace",
        "correlationDefectOp_kron_unit_trace",
        "concrete_4x4_kronecker_partial_trace_witness",
        "concrete_4x4_hamiltonian_defect_certified",
        "nSitePartialTraceExceptPair_unit_trace",
        "nSiteCorrelationDefect_unit_trace",
        "norm1_partialTraceExceptPair_le",
        "partialTraceExceptPair_kron3_unit_trace",
        "edge_degree_eq_vertex_degree_sum_sub_two",
        "graph_degree_factor_eq_two_mul_deg_sub_two",
        "multi_edge_adjacent_commutator_degree_factor_bound",
        "concrete_8x8_multi_edge_partial_trace_and_degree_witness",
        "concrete_8x8_multi_edge_defect_certified",
    ] {
        assert!(theorems.contains(&thm), "{thm}");
    }
    let statement = n.g("statement").as_str().unwrap();
    for name in [
        "hamiltonian_model_discharges_remainder_envelope",
        "hamiltonian_trace_defect_lower_bound",
        "concrete_hamiltonian_defect_certified",
        "partialTrace_kron_unit_trace",
        "concrete_4x4_hamiltonian_defect_certified",
    ] {
        assert!(statement.contains(name), "{name}");
    }
}

#[test]
fn interval_registration_binds_transitive_imports() {
    let data = canonical();
    let src = Source::repo();
    let receipt_path = "dag/derivations/09_information/f2_interval_registration/evidence/lean.json";
    let transitive = "fm/lean/ConstructiveOrderedField.lean";
    assert!(validate_dag_data(&data, &src, Options::default()).unwrap().valid);
    let mut receipt = J::parse(&src.read_text(receipt_path).unwrap()).unwrap();
    if let Some(J::Obj(entries)) = receipt.get_mut("import_closure") {
        let before = entries.len();
        entries.retain(|(k, _)| k != transitive);
        assert_eq!(entries.len() + 1, before);
    } else { panic!("missing closure"); }
    let omitted = src.clone().with_override(receipt_path, receipt.dumps());
    let err = validate_dag_data(&data, &omitted, Options::default()).unwrap_err();
    assert!(err.contains("import_closure omits transitive import"), "{err}");
    let edited = src.clone().with_override(transitive, format!("{}\n-- changed import\n", src.read_text(transitive).unwrap()));
    // Check this receipt before the older receipts that bind the same import.
    let mut registration_first = data.clone();
    let inventory = list(&mut registration_first, "lean_inventory");
    let index = inventory.iter().position(|e| e.g("receipt").as_str() == Some(receipt_path)).unwrap();
    inventory.swap(0, index);
    let err = validate_dag_data(&registration_first, &edited, Options::default()).unwrap_err();
    assert!(err.contains(receipt_path) && err.contains("SHA-256 mismatch"), "{err}");
}

#[test]
fn agent4_grade_one_rows_link_to_their_registered_proofs() {
    use std::collections::{BTreeMap, BTreeSet};

    let source = Source::repo();
    let folder = "dag/derivations/integration/grade_one_agent_4";
    let table = source.read_text(&format!("{folder}/results.tsv")).unwrap();
    let matches = source.read_text("fm/lean/ProofChecks/DerivationSources/Integration/GradeOneAgent4/Matches.lean").unwrap();
    let data = canonical();
    let nodes: BTreeMap<_, _> = data.g("nodes").items().iter()
        .map(|n| (n.g("id").as_str().unwrap(), n)).collect();
    let mut seen = BTreeSet::new();
    for line in table.lines().skip(1) {
        let fields: Vec<_> = line.split('\t').collect();
        let [target, owner, module, theorems, statement, receipt] = fields[..] else {
            panic!("malformed proof row {line}");
        };
        assert!(seen.insert(target), "duplicate {target}");
        let obligation = nodes[target];
        assert_eq!(obligation.g("status_detail").as_str(), Some("DISCHARGED_PROOF_OBLIGATION"), "{target}");
        assert!(obligation.g("statement").as_str().unwrap().starts_with(&format!("Discharged by {owner}. ")));
        assert!(data.g("edges").items().iter().any(|e| is_edge(e, owner, target)
            && e.g("kind").as_str() == Some("extends_to")), "{target} lacks its discharge");
        let proof = nodes[owner];
        assert_eq!(proof.g("bucket").as_str(), Some("DERIVED"), "{owner}");
        let art = proof.g("artifacts");
        assert_eq!(art.g("lean_module").as_str(), Some(module), "{owner}");
        assert_eq!(art.g("receipt_json").as_str(), Some(receipt), "{owner}");
        let registered = art.g("lean_theorems").items();
        assert!(!theorems.is_empty(), "{target} has no named proof");
        for name in theorems.split_whitespace() {
            assert!(registered.iter().any(|v| v.as_str() == Some(name)), "{owner} lacks {name}");
        }
        if module == "Reasoning.FiniteRecoveryChecks" {
            assert_eq!(statement, theorems, "{target}");
        } else {
            let prefix = format!("theorem {statement}");
            assert!(matches.lines().any(|l| l.strip_prefix(&prefix).is_some_and(|s| s.starts_with(' '))),
                "missing statement {statement}");
        }
    }
    let expected = [4861, 4862, 4863, 4864, 4865, 4910, 4911, 4951, 4959, 4982, 6015, 6023, 6308, 6311, 6320, 6337]
        .map(|i| format!("OWE-{i}"));
    assert_eq!(seen, expected.iter().map(String::as_str).collect());
}

#[test]
fn source_readout_table_matches_each_discharge() {
    use std::collections::{BTreeMap, BTreeSet};

    let source = Source::repo();
    let table = source.read_text("dag/derivations/integration/agent4_source_readouts/results.tsv").unwrap();
    let data = canonical();
    let nodes: BTreeMap<_, _> = data.g("nodes").items().iter()
        .map(|n| (n.g("id").as_str().unwrap(), n)).collect();
    let mut seen = BTreeSet::new();
    for row in table.lines().skip(1) {
        let columns: Vec<_> = row.split('\t').collect();
        let [target, owner, theorem, path, result] = columns[..] else { panic!("malformed row {row}") };
        assert!(seen.insert(target), "duplicate {target}");
        assert_eq!(nodes[target].g("status_detail").as_str(), Some("DISCHARGED_PROOF_OBLIGATION"));
        let proof = nodes[owner];
        assert_eq!(proof.g("statement").as_str(), Some(result), "{owner}");
        let artifacts = proof.g("artifacts");
        assert_eq!(artifacts.g("lean_module").as_str(), Some("Reasoning.SourceReadouts"));
        assert_eq!(artifacts.g("lean_theorems").items().len(), 1);
        assert_eq!(artifacts.g("lean_theorems").items()[0].as_str(), Some(theorem), "{target}");
        assert!(artifacts.g("doc_refs").items().iter().any(|r| r.as_str() == Some(path)),
            "{owner} does not cite {path}");
        assert!(source.read_text(path).is_ok(), "missing source for {target}");
        assert!(data.g("edges").items().iter().any(|e| {
            e.g("from").as_str() == Some(owner) && e.g("to").as_str() == Some(target)
                && e.g("kind").as_str() == Some("extends_to")
        }), "missing discharge from {owner} to {target}");
    }
    let expected = [4853, 4855, 4856, 4912, 4913, 4920, 4924, 4929, 4930, 4931,
        4932, 4933, 4939, 4940, 4941, 4942, 4945, 4947, 4962, 4973].map(|n| format!("OWE-{n}"));
    assert_eq!(seen, expected.iter().map(String::as_str).collect());
}

#[test]
fn agent4_genesis_owners_include_every_promised_clause() {
    use std::collections::{BTreeMap, BTreeSet};

    let table = Source::repo()
        .read_text("dag/derivations/integration/agent4_grade_two_genesis/manifest.tsv").unwrap();
    let data = canonical();
    let nodes: BTreeMap<_, _> = data.g("nodes").items().iter()
        .map(|n| (n.g("id").as_str().unwrap(), n)).collect();
    let mut targets = BTreeSet::new();
    for row in table.lines().skip(1) {
        let columns: Vec<_> = row.split('\t').collect();
        let [target, owner, title, result, declarations, _sources] = columns[..] else {
            panic!("invalid worksheet row {row}");
        };
        assert!(targets.insert(target), "duplicate {target}");
        assert_eq!(nodes[target].g("status_detail").as_str(), Some("DISCHARGED_PROOF_OBLIGATION"));
        assert_eq!(nodes[owner].g("title").as_str(), Some(title));
        assert_eq!(nodes[owner].g("statement").as_str(), Some(result));
        let artifacts = nodes[owner].g("artifacts");
        assert_eq!(artifacts.g("lean_module").as_str(), Some("Reasoning.AgentFour.GenesisResults"));
        let registered: Vec<_> = artifacts.g("lean_theorems").items().iter()
            .map(|n| n.as_str().unwrap()).collect();
        assert_eq!(registered, declarations.split(',').collect::<Vec<_>>(), "{target}");
        assert!(data.g("edges").items().iter().any(|e| {
            e.g("from").as_str() == Some(owner) && e.g("to").as_str() == Some(target)
                && e.g("kind").as_str() == Some("extends_to")
        }), "{owner} does not discharge {target}");
    }
    assert_eq!(targets.len(), 20);
}
