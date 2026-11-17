//! Validation of dag/test_gap_catalog.json and dag/test_gap_catalog.md against the derivation
//! DAG (3347 nodes).
//!
//! Checked: both artifacts exist and exceed 50 kB; top-level metadata; the catalog's node ids
//! are the DAG's node ids; per-node fields and sub-fields are present; the four gap lists of
//! each reviewed node are non-empty lists of strings longer than 10 characters and carry an item of
//! each adversary (counting items moved to existing_tests_execution_evidence); critique texts
//! exceed a minimum length; the systemic-vulnerability list names seven topics and its files
//! exist; the census numbers equal the sums over the nodes; no forbidden term occurs in either
//! artifact. Pending entries carry no adversarial test prescriptions or formal critique text.
//!
//! Not checked: that any listed gap is real or that any critique is correct.

use codex_check_common::{read_json, repo_path};
use serde_json::Value;
use std::collections::BTreeSet;

const JSON_CATALOG: &str = "dag/test_gap_catalog.json";
const MD_CATALOG: &str = "dag/test_gap_catalog.md";

/// Forbidden terms; a two-word term allows any white space between its words.
const FORBIDDEN: &[&[&str]] = &[
    &["metaphysics"], &["ontology"], &["philosophy"], &["philosophical"], &["proves"], &["prove"],
    &["proved"], &["proving"], &["guarantees"], &["mathematically", "verifies"], &["fundamentally"],
    &["true", "intelligence"], &["impossible"], &["universal"], &["flawless"], &["perfectly"],
    &["clearly"], &["obviously"], &["simply"], &["merely"], &["weaponized"], &["gpt"], &["gemini"],
    &["claude"], &["chatgpt"], &["openai"], &["anthropic"],
];

const NODE_FIELDS: &[&str] = &[
    "id", "code", "layer", "bucket", "tripartite_status", "status_detail", "title", "current_coverage",
    "adversary_1_findings", "adversary_2_findings", "key_adversarial_vulnerabilities", "missing_unit_tests",
    "missing_integration_tests", "missing_end_to_end_tests", "missing_mutation_tests",
];
const COVERAGE_FIELDS: &[&str] = &[
    "lean_theorems_count", "rust_checks", "standalone_rust_mechanization", "meta_validation_only",
    "incoming_edge_count", "outgoing_edge_count",
];
const ADV1_FIELDS: &[&str] = &["role", "soundness_critique", "prose_vs_code", "boundaries_and_assumptions"];
const ADV2_FIELDS: &[&str] = &["role", "mechanization_assessment", "integration_seams", "admission_traceability"];
const GAP_LISTS: &[&str] = &["missing_unit_tests", "missing_integration_tests", "missing_end_to_end_tests", "missing_mutation_tests"];

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The forbidden terms that occur in `text` as whole words, case-insensitively.
fn forbidden_terms(text: &str) -> BTreeSet<String> {
    let chars: Vec<char> = text.to_lowercase().chars().collect();
    let starts_with = |at: usize, word: &str| -> Option<usize> {
        let w: Vec<char> = word.chars().collect();
        (chars.len() >= at + w.len() && chars[at..at + w.len()] == w[..]).then_some(at + w.len())
    };
    let mut found = BTreeSet::new();
    for i in 0..chars.len() {
        if i > 0 && is_word(chars[i - 1]) {
            continue;
        }
        for term in FORBIDDEN {
            let Some(mut end) = starts_with(i, term[0]) else { continue };
            let mut ok = true;
            for word in &term[1..] {
                let mut j = end;
                while j < chars.len() && chars[j].is_whitespace() {
                    j += 1;
                }
                match starts_with(j, word) {
                    Some(e) if j > end => end = e,
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && !(end < chars.len() && is_word(chars[end])) {
                found.insert(term.join(" "));
            }
        }
    }
    found
}

fn catalog() -> Value {
    read_json(JSON_CATALOG).expect("catalog JSON")
}

fn nodes(catalog: &Value) -> &serde_json::Map<String, Value> {
    catalog["nodes"].as_object().expect("nodes object")
}

fn missing(v: &Value, fields: &[&str]) -> Vec<String> {
    fields.iter().filter(|f| v.get(**f).is_none()).map(|f| f.to_string()).collect()
}

fn chars_trimmed(v: &Value) -> usize {
    v.as_str().map_or(0, |s| s.trim().chars().count())
}

fn len(v: &Value) -> usize {
    v.as_array().map_or(0, Vec::len)
}

fn review_pending(node: &Value) -> bool {
    node["adversarial_review"] == "PENDING"
}

#[test]
fn forbidden_term_scanner_matches_whole_words_only() {
    assert_eq!(forbidden_terms("It Proves x; mathematically \n verifies; improves; universally; GPT."),
        BTreeSet::from(["proves".to_string(), "mathematically verifies".to_string(), "gpt".to_string()]));
    assert!(forbidden_terms("approved improvement, a simplyfied claudette").is_empty());
}

#[test]
fn artifacts_exist_and_non_empty() {
    for rel in [JSON_CATALOG, MD_CATALOG] {
        let size = std::fs::metadata(repo_path(rel)).unwrap_or_else(|_| panic!("Missing required artifact: {rel}")).len();
        assert!(size > 50_000, "{rel} has {size} bytes");
    }
}

#[test]
fn top_level_metadata() {
    let c = catalog();
    assert_eq!(c["schema_version"], "1.0.0");
    assert!(c["title"].as_str().unwrap_or("").contains("Two-Person Adversarial Test Gap Catalog"));
    assert_eq!(len(&c["auditors"]), 2);
    for key in ["auditors", "claim_hygiene_summary", "systemic_vulnerabilities", "census_summary", "nodes"] {
        assert!(c.get(key).is_some(), "missing {key}");
    }
}

#[test]
fn covers_all_derivation_dag_nodes() {
    let dag = codex_check_common::dag().unwrap();
    let dag_ids: Vec<&str> = codex_check_common::dag_nodes(&dag).iter().filter_map(|n| n["id"].as_str()).collect();
    assert_eq!(dag_ids.len(), 3347);
    let c = catalog();
    let catalog_ids: BTreeSet<&str> = nodes(&c).keys().map(String::as_str).collect();
    assert_eq!(catalog_ids.len(), 3347);
    assert_eq!(dag_ids.into_iter().collect::<BTreeSet<_>>(), catalog_ids);
}

#[test]
fn node_schema_completeness() {
    let c = catalog();
    for (nid, node) in nodes(&c) {
        assert_eq!(missing(node, NODE_FIELDS), Vec::<String>::new(), "Node {nid} is missing fields");
        assert_eq!(missing(&node["current_coverage"], COVERAGE_FIELDS), Vec::<String>::new(), "Node {nid} current_coverage");
        assert_eq!(missing(&node["adversary_1_findings"], ADV1_FIELDS), Vec::<String>::new(), "Node {nid} adversary_1_findings");
        assert_eq!(missing(&node["adversary_2_findings"], ADV2_FIELDS), Vec::<String>::new(), "Node {nid} adversary_2_findings");
    }
}

#[test]
fn all_gap_categories_contain_valid_items_or_execution_evidence() {
    let c = catalog();
    for (nid, node) in nodes(&c) {
        for cat in GAP_LISTS {
            let list = node[*cat].as_array().unwrap_or_else(|| panic!("Node {nid} {cat} is not a list"));
            // Execution-only requests move to evidence; a completed category may be empty.
            if review_pending(node) {
                assert!(list.is_empty(), "Pending node {nid} already carries items for {cat}");
            } else if list.is_empty() {
                assert!(len(&node["existing_tests_execution_evidence"]) > 0,
                    "Node {nid} has neither missing tests nor execution evidence for {cat}");
            }
            for (idx, item) in list.iter().enumerate() {
                assert!(item.is_string(), "Node {nid} {cat}[{idx}] is not a string");
                assert!(chars_trimmed(item) > 10, "Node {nid} {cat}[{idx}] too short: {item}");
            }
        }
    }
}

#[test]
fn both_adversaries_represented_in_test_categories() {
    let c = catalog();
    let audit = read_json("dag/tripartite_correspondence_audit.json").expect("audit JSON");
    let dag = codex_check_common::dag().unwrap();
    for (nid, node) in nodes(&c) {
        if review_pending(node) {
            for (field, endpoint) in [("incoming_edge_count", "to"), ("outgoing_edge_count", "from")] {
                let count = dag["edges"].as_array().unwrap().iter()
                    .filter(|edge| edge[endpoint] == nid.as_str()).count();
                assert_eq!(node["current_coverage"][field], count, "Pending node {nid}: {field}");
            }
            assert_eq!(node["adversary_2_findings"]["mechanization_assessment"],
                "Independent adversarial assessment is pending; execution status is reported separately.");
            // Machine execution state is independent of authored adversarial review.
            // Pending nodes may carry automatic gated-status rows, never invented critique.
            let audited = audit["nodes"].as_array().unwrap().iter()
                .find(|n| n["id"] == nid.as_str()).unwrap();
            let gated = audited["facets"]["mechanization"]["gated_checks"].as_array().unwrap();
            let evidence = node["existing_tests_execution_evidence"].as_array().unwrap();
            let expected: BTreeSet<_> = gated.iter().map(|r| r["check"].as_str().unwrap()).collect();
            let actual: BTreeSet<_> = evidence.iter().map(|r| r["check"].as_str().unwrap()).collect();
            assert_eq!(actual, expected, "Pending node {nid}");
            assert_eq!(actual.len(), evidence.len(), "Duplicate status for {nid}");
            for row in evidence {
                let rec = gated.iter().find(|r| r["check"] == row["check"]).unwrap();
                assert_eq!(row["item"], "Gated suite execution evidence.", "Pending node {nid}");
                assert_eq!(row["execution_status"], rec["status"], "Pending node {nid}");
                assert_eq!(row["sufficient"], rec["status"] == "MUTATION_EXECUTION_VERIFIED", "Pending node {nid}");
            }
            continue;
        }
        // an execution request for an existing check moves to
        // existing_tests_execution_evidence; it still counts for its adversary
        let moved: Vec<&str> = node["existing_tests_execution_evidence"].as_array().into_iter().flatten().filter_map(|r| r["item"].as_str()).collect();
        for cat in GAP_LISTS {
            let items: Vec<&str> = node[*cat].as_array().into_iter().flatten().filter_map(Value::as_str).chain(moved.iter().copied()).collect();
            assert!(items.iter().any(|i| i.contains("[Adversary 1 - Formal Soundness]")), "Node {nid} {cat} missing Adversary 1 items");
            assert!(items.iter().any(|i| i.contains("[Adversary 2 - Mechanization]")), "Node {nid} {cat} missing Adversary 2 items");
        }
    }
}

#[test]
fn adversary_critique_text_non_empty() {
    let c = catalog();
    for (nid, node) in nodes(&c) {
        for field in &ADV1_FIELDS[1..] {
            let chars = chars_trimmed(&node["adversary_1_findings"][*field]);
            if review_pending(node) {
                assert_eq!(chars, 0, "Pending node {nid} already carries {field}");
            } else {
                assert!(chars > 20, "Node {nid} {field}");
            }
        }
        for field in &ADV2_FIELDS[1..] {
            assert!(chars_trimmed(&node["adversary_2_findings"][*field]) > 10, "Node {nid} {field}");
        }
    }
}

#[test]
fn key_vulnerabilities_populated() {
    let c = catalog();
    for (nid, node) in nodes(&c) {
        assert!(node["key_adversarial_vulnerabilities"].is_array(), "Node {nid}");
        assert!(len(&node["key_adversarial_vulnerabilities"]) > 0, "Node {nid} key_adversarial_vulnerabilities is empty");
    }
}

#[test]
fn systemic_vulnerabilities_coverage() {
    let c = catalog();
    let vulns = c["systemic_vulnerabilities"].as_array().expect("systemic_vulnerabilities list");
    assert!(vulns.len() >= 7);
    let titles: Vec<&str> = vulns.iter().filter_map(|v| v["title"].as_str()).collect();
    assert_eq!(titles.len(), vulns.len(), "every vulnerability has a title");
    for topic in [
        "Zero-Assertion", "Mechanization Facet Inflation", "Trotter Characteristic Polynomials", "Discrete Gauss-Bonnet",
        "Memoryless Refusal Register", "Admission Chain Bypasses", "Disconnected Open Bridge Obligations",
    ] {
        assert!(titles.iter().any(|t| t.contains(topic)), "Missing systemic vulnerability topic: {topic}");
    }
    for v in vulns {
        assert_eq!(missing(v, &["id", "title", "severity", "affected_files", "description", "epistemic_impact", "remediation"]), Vec::<String>::new());
        assert!(len(&v["affected_files"]) > 0);
    }
}

#[test]
fn census_summary_arithmetic_consistency() {
    let c = catalog();
    let census = &c["census_summary"];
    let nodes = nodes(&c);
    let n = |key: &str| census[key].as_u64().unwrap_or_else(|| panic!("census {key} is not a count")) as usize;
    let status = |s: &str| nodes.values().filter(|x| x["tripartite_status"] == s).count();

    assert_eq!(n("total_nodes_audited"), nodes.len());
    assert_eq!(n("total_nodes_audited"), 3347);
    let (perfected, cond, non) = (status("PERFECTED"), status("CONDITIONALLY_PERFECTED"), status("NON_PERFECTED"));
    assert_eq!(n("perfected_nodes"), perfected);
    assert_eq!(n("conditionally_perfected_nodes"), cond);
    assert_eq!(n("non_perfected_nodes"), non);
    assert_eq!(perfected + cond + non, 3347);

    let meta_only = nodes.values().filter(|x| x["current_coverage"]["meta_validation_only"] == true).count();
    assert_eq!(n("nodes_missing_standalone_rust_mechanization"), meta_only);
    // Six nodes retain only the Lean receipt runners. DER-340 adds the priced
    // observation digest and Lean mutation checks.
    assert_eq!(n("nodes_missing_standalone_rust_mechanization"), 7);

    let meta_only_scripts = [
        "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs",
        "code/rust/checks/checks_g07/src/bin/check_admission_replay.rs",
        "code/rust/checks/checks_g09/tests/priced_observation_digests.rs",
        "code/rust/checks/checks_g09/tests/test_priced_observation_mutations.rs",
    ];
    let dag = codex_check_common::dag().unwrap();
    let (mut earlier, mut layer6) = (BTreeSet::new(), BTreeSet::new());
    for (nid, node) in nodes {
        let dag_node = codex_check_common::dag_nodes(&dag).iter().find(|d| d["id"] == nid.as_str()).unwrap_or_else(|| panic!("{nid} not in DAG"));
        let empty = Vec::new();
        let artifacts = &dag_node["artifacts"];
        let rust_checks = artifacts["rust_checks"].as_array().unwrap_or(&empty);
        let cov = &node["current_coverage"];
        let has_rust_module = artifacts["rust_modules"].as_array().into_iter().flatten()
            .filter_map(Value::as_str).any(|path| repo_path(path).is_file());
        let has_direct_check = rust_checks.iter()
            .any(|check| !meta_only_scripts.contains(&check.as_str().unwrap_or("")));
        let standalone = has_direct_check || has_rust_module;
        assert_eq!(cov["standalone_rust_mechanization"], standalone, "{nid}");
        assert_eq!(cov["meta_validation_only"], !rust_checks.is_empty() && !standalone, "{nid}");
        if rust_checks.iter().any(|c| c == "code/rust/checks/checks_g02/tests/test_wdp_earlier_layers_suites.rs") {
            earlier.insert(nid.clone());
        }
        if rust_checks.iter().any(|c| c == "code/rust/checks/checks_g02/tests/test_wdp_layer6_suites.rs") {
            layer6.insert(nid.clone());
        }
        assert_eq!(cov["rust_checks"].as_array().unwrap_or(&empty), rust_checks, "{nid} rust_checks differ from the DAG");
    }
    assert_eq!(earlier.len(), 18);
    assert_eq!(layer6.len(), 26);
    let overlap: Vec<&String> = earlier.intersection(&layer6).collect();
    assert!(overlap.is_empty(), "False provenance overlap between earlier-layers and layer-6 suites: {overlap:?}");

    for vuln in c["systemic_vulnerabilities"].as_array().into_iter().flatten() {
        for rel in vuln["affected_files"].as_array().into_iter().flatten().filter_map(Value::as_str) {
            if !rel.contains('*') {
                assert!(repo_path(rel).exists(), "Vulnerability {} references non-existent file {rel}", vuln["id"]);
            }
        }
    }

    let total = |key: &str| nodes.values().map(|x| len(&x[key])).sum::<usize>();
    let (unit, integ, e2e, mutation) = (total(GAP_LISTS[0]), total(GAP_LISTS[1]), total(GAP_LISTS[2]), total(GAP_LISTS[3]));
    assert_eq!(n("total_missing_unit_tests"), unit);
    assert_eq!(n("total_missing_integration_tests"), integ);
    assert_eq!(n("total_missing_end_to_end_tests"), e2e);
    assert_eq!(n("total_missing_mutation_tests"), mutation);
    assert_eq!(n("total_missing_test_items"), unit + integ + e2e + mutation);
}

#[test]
fn claim_hygiene_across_json_catalog() {
    let raw = std::fs::read_to_string(repo_path(JSON_CATALOG)).unwrap();
    let found = forbidden_terms(&raw);
    assert!(found.is_empty(), "Claim hygiene forbidden terms in test_gap_catalog.json: {found:?}");
}

#[test]
fn claim_hygiene_across_markdown_catalog() {
    let raw = std::fs::read_to_string(repo_path(MD_CATALOG)).unwrap();
    let found = forbidden_terms(&raw);
    assert!(found.is_empty(), "Claim hygiene forbidden terms in test_gap_catalog.md: {found:?}");
}
