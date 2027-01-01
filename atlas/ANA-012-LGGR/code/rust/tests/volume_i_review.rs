//! Bind the correspondence to the exact checked inputs; never infer import from replay.
use lggr_derivations::volume_i::lean_comparison_csv;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};


const REVIEW: &str = "dag/derivations/11_archive_papers/volume_i";

fn root() -> lggr_derivations::repo::Root {
    lggr_derivations::repo::Root
}

fn bytes(path: &str) -> Vec<u8> {
    std::fs::read(root().join(path)).unwrap()
}

fn json(path: &str) -> Value {
    serde_json::from_slice(&bytes(path)).unwrap()
}

fn review(name: &str) -> Value {
    json(&format!("{REVIEW}/{name}.json"))
}

// Selecting a new successful replay is explicit; the runner never rewrites this pointer.
fn active_receipt_path() -> String {
    let selection = review("evidence/active_replay");
    assert_eq!(selection["schema"], "lggr.active_replay/1");
    let p = selection["receipt"].as_str().unwrap();
    assert!(p.starts_with(&format!("{REVIEW}/evidence/replays/")));
    assert!(!p.contains("..") && !p.contains('\\'));
    assert!(p.ends_with("/replay_receipt.json"));
    assert_eq!(hash(&bytes(p)), selection["sha256"]);
    p.to_string()
}

fn active_receipt() -> Value {
    json(&active_receipt_path())
}

fn hash(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

fn text_hash(path: &str) -> String {
    hash(
        String::from_utf8(bytes(path))
            .unwrap()
            .replace("\r\n", "\n")
            .as_bytes(),
    )
}

#[test]
fn volume_i_claims_resolve_to_checked_declarations_and_closed_migration_gate() {
    let matrix = review("claim_correspondence");
    let receipt = active_receipt();
    let gate = review("migration_gate");
    let dag = json("dag/derivation_dag.json");
    let nodes: BTreeMap<_, _> = dag["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|n| n["id"].as_str().unwrap().starts_with("LGGR-PI-"))
        .map(|n| (n["id"].as_str().unwrap(), n))
        .collect();
    let tests = String::from_utf8(bytes("code/rust/tests/volume_i.rs")).unwrap();
    let mut ids = BTreeSet::new();
    let mut dispositions = BTreeMap::<&str, usize>::new();
    for c in matrix["claims"].as_array().unwrap() {
        let id = c["id"].as_str().unwrap();
        assert!(ids.insert(id), "duplicate {id}");
        let n = nodes[id];
        assert_eq!(c["source_record"], n["source_record"], "{id}");
        assert_eq!(
            c["disposition"], n["volume_i_review"]["disposition"],
            "{id}"
        );
        assert_eq!(c["omega_commit"], receipt["omega_commit"], "{id}");
        *dispositions
            .entry(c["disposition"].as_str().unwrap())
            .or_default() += 1;
        for d in c["source_declarations"].as_array().unwrap() {
            let checked = &receipt["declarations"]["source"][d["name"].as_str().unwrap()];
            assert!(!checked.is_null(), "unchecked source declaration: {id}");
            assert_eq!(d["type"], checked["type"], "{id}");
            assert_eq!(d["axioms"], checked["axioms"], "{id}");
        }
        for t in c["target"].as_array().unwrap() {
            assert_eq!(
                t["source_sha256"],
                receipt["omega_source_sha256"][t["source"].as_str().unwrap()],
                "{id}"
            );
            for theorem in t["theorems"].as_array().unwrap() {
                assert!(
                    !receipt["declarations"]["omega"][theorem.as_str().unwrap()].is_null(),
                    "unchecked target declaration: {id}: {theorem}"
                );
            }
        }
        for test in c["new_local_rust_tests"].as_array().unwrap() {
            assert!(
                tests.contains(&format!("fn {}(", test.as_str().unwrap())),
                "missing test: {id}: {test}"
            );
        }
        assert_eq!(c["migration"]["deletion_eligible"], false, "{id}");
        assert_eq!(n["volume_i_review"]["deletion_eligible"], false, "{id}");
    }
    assert_eq!(ids, nodes.keys().copied().collect());
    assert_eq!(matrix["claim_count"].as_u64().unwrap() as usize, ids.len());
    for disposition in dispositions.keys() {
        assert!(matrix["dispositions"][disposition].is_string());
    }
    assert_eq!(matrix["omega_commit"], receipt["omega_commit"]);
    assert_eq!(gate["destination_commit_observed"], receipt["omega_commit"]);
    assert_eq!(gate["deletion_eligible"], false);
    assert!(gate["removal_candidates"].as_array().unwrap().is_empty());
    assert!(gate["gates"]
        .as_array()
        .unwrap()
        .iter()
        .any(|g| g["passed"] == false));
}

#[test]
fn volume_i_replay_receipt_binds_inputs_types_axioms_and_independent_outputs() {
    let plan = review("replay_plan");
    let receipt = active_receipt();
    assert_eq!(
        receipt["plan_sha256"],
        text_hash(&format!("{REVIEW}/replay_plan.json"))
    );
    for field in ["source_commit", "omega_commit"] {
        assert_eq!(receipt[field], plan[field], "{field}");
    }
    for field in ["source_toolchain", "omega_toolchain"] {
        let version = plan[field].as_str().unwrap().split(":v").nth(1).unwrap();
        assert!(receipt[field]
            .as_str()
            .unwrap()
            .starts_with(&format!("Lean (version {version},")));
    }
    for (p, digest) in receipt["audit_inputs"].as_object().unwrap() {
        // The receipt records dag/derivations/archive_review/. Those files now live in 11_archive_papers.
        let current = p
            .strip_prefix("dag/derivations/archive_review/")
            .map(|rest| format!("dag/derivations/11_archive_papers/{rest}"))
            .unwrap_or_else(|| p.clone());
        assert_eq!(
            *digest,
            text_hash(&current),
            "changed replay input: {p}; rerun volume_i_audit"
        );
    }
    for f in plan["source_lean_files"].as_array().unwrap() {
        let name = f["name"].as_str().unwrap();
        let p = format!(
            "{}/lean4/{name}",
            plan["source_directory"].as_str().unwrap()
        );
        assert_eq!(
            f["sha256"],
            hash(&bytes(&p)),
            "published input changed: {p}"
        );
        assert_eq!(receipt["published_lean_sha256"][name], f["sha256"]);
    }
    for m in plan["omega_modules"].as_array().unwrap() {
        assert_eq!(
            receipt["omega_source_sha256"][m["path"].as_str().unwrap()],
            m["sha256"]
        );
    }
    for (side, names) in [
        ("source", "source_declarations"),
        ("omega", "omega_theorems"),
    ] {
        let checked = receipt["declarations"][side].as_object().unwrap();
        let expected: BTreeSet<&str> = plan[names]
            .as_array()
            .unwrap()
            .iter()
            .map(|n| {
                if side == "omega" {
                    n["name"].as_str().unwrap()
                } else {
                    n.as_str().unwrap()
                }
            })
            .collect();
        assert_eq!(
            checked.keys().map(String::as_str).collect::<BTreeSet<_>>(),
            expected
        );
        for (name, d) in checked {
            assert!(d["type"].as_str().unwrap().contains(name));
            for axiom in d["axioms"].as_array().unwrap() {
                let a = axiom.as_str().unwrap();
                assert!(
                    matches!(a, "propext" | "Quot.sound")
                        || (side == "source" && a == "Classical.choice"),
                    "unexpected axiom: {name}: {a}"
                );
            }
        }
    }
    assert!(receipt["steps"]
        .as_array()
        .unwrap()
        .iter()
        .all(|s| s["exit_code"] == 0));
    let csv = bytes(&active_receipt_path().replace("replay_receipt.json", "omega_rust_counts.csv"));
    assert_eq!(hash(&csv), receipt["finite_comparison"]["csv_sha256"]);
    assert_eq!(csv, lean_comparison_csv().as_bytes());
    assert_eq!(receipt["finite_comparison"]["exact_match"], true);
    assert_eq!(receipt["deletion_eligible"], false);
    let results = review("evidence/test_results");
    assert_eq!(results["omega_commit"], receipt["omega_commit"]);
    for (p, digest) in results["local_numeric_tests"]["source_sha256_lf"]
        .as_object()
        .unwrap()
    {
        assert_eq!(*digest, text_hash(p), "changed numeric test input: {p}");
    }
}

#[test]
fn initial_replay_runner_and_receipt_remain_preserved() {
    let history = review("evidence/replay_input_history");
    let preserved = history["preserved_source"].as_str().unwrap();
    let receipt = json(history["receipt"].as_str().unwrap());
    let original = history["original_path"].as_str().unwrap();
    assert_eq!(hash(&bytes(preserved)), history["sha256"]);
    assert_eq!(text_hash(preserved), history["normalized_lf_sha256"]);
    assert_eq!(
        receipt["audit_inputs"][original],
        history["normalized_lf_sha256"]
    );
}

// Keep migration accounting separate from historical proof-status labels.
#[test]
fn migration_checkpoint_partitions_claims_and_keeps_publication_retirement_closed() {
    let checkpoint = review("milestone_after_p3");
    let matrix = review("claim_correspondence");
    let dag = json("dag/derivation_dag.json");
    let mut groups = BTreeMap::new();
    for (key, state) in [
        ("complete_scoped", "SCOPED_IMPORT_VERIFIED_ON_MAIN"),
        ("partial_or_assessment", "PARTIAL_OR_ASSESSMENT_ON_MAIN"),
        ("initial_mapping_only", "INITIAL_MAPPING_ONLY"),
    ] {
        for id in checkpoint["volume_i"]["classification"][key]
            .as_array()
            .unwrap()
        {
            assert!(
                groups.insert(id.as_str().unwrap(), state).is_none(),
                "overlapping claim groups"
            );
        }
    }
    assert_eq!(groups.len(), matrix["claims"].as_array().unwrap().len());
    for claim in matrix["claims"].as_array().unwrap() {
        let id = claim["source_id"].as_str().unwrap();
        let current = &claim["migration_checkpoint"];
        assert_eq!(current["state"], groups[id], "{id}");
        assert_eq!(current["omega_commit"], checkpoint["omega_commit"]);
        assert_eq!(current["deletion_eligible"], false);
        assert_eq!(current["full_volume_i_import"], false);
        let node = dag["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|n| n["id"] == claim["id"])
            .unwrap();
        assert_eq!(node["volume_i_review"]["migration_checkpoint"], *current);
        assert_eq!(node["status"], "ARCHIVED_UNREPLAYED");
        assert!(root().join(current["evidence"].as_str().unwrap()).is_file());
    }
    let completed = checkpoint["volume_i"]["completed_scoped"]
        .as_array()
        .unwrap();
    let completed_ids: BTreeSet<_> = completed
        .iter()
        .map(|r| r["claim"].as_str().unwrap())
        .collect();
    let expected_ids: BTreeSet<_> = groups
        .iter()
        .filter(|(_, state)| **state == "SCOPED_IMPORT_VERIFIED_ON_MAIN")
        .map(|(id, _)| *id)
        .collect();
    assert_eq!(completed.len(), completed_ids.len());
    assert_eq!(completed_ids, expected_ids);
    for field in ["deletion_eligible"] {
        assert_eq!(checkpoint["compression"][field], false);
    }
    assert!(checkpoint["compression"]["removal_candidates"]
        .as_array()
        .unwrap()
        .is_empty());
    let f3 = matrix["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["source_id"] == "F3")
        .unwrap();
    assert_eq!(
        f3["migration_checkpoint"]["targets"],
        serde_json::json!(["DER-9132"])
    );
    let p3 = review("evidence/p3_reference_engine");
    assert_eq!(p3["omega_commit"], checkpoint["omega_commit"]);
    assert_eq!(p3["complete_scoped_import"], true);
    assert_eq!(p3["full_volume_i_import"], false);
    assert_eq!(p3["lggr_deletion_eligible"], false);
    for log in checkpoint["verification"]["logs"].as_array().unwrap() {
        assert_eq!(hash(&bytes(log["path"].as_str().unwrap())), log["sha256"]);
        assert_eq!(log["exit_code"], 0);
        for result in log["results"].as_array().unwrap() {
            assert_eq!(result["failed"], 0);
            assert_eq!(result["ignored"], 0);
        }
    }
}
