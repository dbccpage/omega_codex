//! DER-9127 registration of the unchanged, scoped F2 interval proof.
//! Enable the Lean replay with --include-ignored; ordinary execution is custody only.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::Harness;
use codex_check_common::{repo_root, sha256_hex};
use serde_json::{json, Value};
use std::collections::BTreeSet;

const DIR: &str = "dag/derivations/09_information/f2_interval_registration";
const SOURCE: &str = "fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean";
const MODULE: &str = "WitnessedDifference.F2.IntervalDomain";
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.ActivationScore"),
    timeout: true,
    ..Harness::new(SOURCE, "F2Registration.lean")
};
fn read(path: &str) -> String {
    std::fs::read_to_string(recorded_path(&repo_root(), path))
        .unwrap()
        .replace("\r\n", "\n")
}
fn data(path: &str) -> Value {
    serde_json::from_str(&read(path)).unwrap()
}
fn hash(path: &str) -> String {
    sha256_hex(&std::fs::read(recorded_path(&repo_root(), path)).unwrap())
}
fn names() -> Vec<String> {
    H.original()
        .lines()
        .filter_map(|l| l.strip_prefix("theorem "))
        .map(|l| format!("F2IntervalDomain.{}", l.split_whitespace().next().unwrap()))
        .collect()
}

#[test]
fn registration_custody_and_graph_binding() {
    let r = data(&format!("{DIR}/evidence/lean.json"));
    let m = data(&format!("{DIR}/evidence/registration.json"));
    assert_eq!(m["registered_der_node"], "DER-9127");
    assert_eq!(m["module"], MODULE);
    for flag in ["complete_f2_import", "lggr_deletion_eligible"] {
        assert_eq!(m[flag], false, "{flag}");
    }
    assert_eq!(m["default_lake_root"], true);
    // Relocation rewrote paths in the current manifest. The registered digest
    // still identifies its pre-relocation bytes; do not re-pin it from today.
    let historical_blob = format!(
        "daa9cec2eb58801d859bf38ee8b737960dd1c066:{}",
        m["historical_manifest"].as_str().unwrap()
    );
    let historical = std::process::Command::new("git")
        .args(["cat-file", "blob", &historical_blob])
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert!(historical.status.success(), "historical manifest blob must be available");
    assert_eq!(sha256_hex(&historical.stdout), m["historical_manifest_sha256"]);
    assert_eq!(hash(&format!("{DIR}/evidence/lean.json")), m["receipt_sha256"]);
    assert_eq!(
        hash(&format!("{DIR}/evidence/theorem_types.txt")),
        m["theorem_types_sha256"]
    );
    assert_eq!(r["source"], SOURCE);
    assert_eq!(r["source_sha256"], hash(SOURCE));
    assert_eq!(r["toolchain"], read("lean-toolchain").trim());
    assert_eq!(r["allowed_axioms"], json!(["Quot.sound", "propext"]));
    assert_eq!(r["theorems_checked"], 24);
    assert_eq!(r["verified"], true);
    let ns = names();
    let actual: BTreeSet<_> = ns.iter().cloned().collect();
    assert_eq!(ns.len(), 24);
    assert_eq!(actual.len(), 24);
    assert_eq!(
        r["dependencies"]
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>(),
        actual
    );
    for field in ["direct_imports", "import_closure"] {
        for (p, digest) in r[field].as_object().unwrap() {
            assert_eq!(hash(p), *digest, "{p}");
        }
    }
    // The current graph's validator independently reconstructs this transitive closure.
    let dag = data("dag/derivation_dag.json");
    let n = dag["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|n| n["id"] == "DER-9127")
        .unwrap();
    assert_eq!(n["artifacts"]["lean_file"], SOURCE);
    assert_eq!(n["artifacts"]["lean_module"], MODULE);
    assert_eq!(n["artifacts"]["receipt_json"], format!("{DIR}/evidence/lean.json"));
    assert_eq!(n["artifacts"]["lean_theorems"], json!(ns));
    for (from, kind) in [
        ("OWE-01", "supplies_terms"),
        ("DER-9126", "derives"),
        ("DER-9124", "derives"),
    ] {
        assert!(dag["edges"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["from"] == from && e["to"] == "DER-9127" && e["kind"] == kind));
    }
}

#[test]
#[ignore = "elaborates all 24 exact theorem types and axiom reports in pinned Lean"]
fn registered_types_and_axioms_replay() {
    let ns = names();
    let mut text = H.original();
    text.push_str("\nset_option format.width 120\n");
    for n in &ns {
        text.push_str(&format!("#check @{n}\n"));
    }
    let types = H.compile(&text);
    assert!(types.ok(), "{}", types.out);
    assert_eq!(
        types.out.replace("\r\n", "\n"),
        read(&format!("{DIR}/evidence/theorem_types.txt"))
    );
    let mut text = H.original();
    for n in &ns {
        text.push_str(&format!("\n#print axioms {n}\n"));
    }
    let ax = H.compile(&text);
    assert!(ax.ok(), "{}", ax.out);
    let receipt = data(&format!("{DIR}/evidence/lean.json"));
    let mut expected = String::new();
    for n in &ns {
        let deps: Vec<_> = receipt["dependencies"][n]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap())
            .collect();
        assert!(deps.iter().all(|a| matches!(*a, "propext" | "Quot.sound")));
        if deps.is_empty() {
            expected.push_str(&format!("'{n}' does not depend on any axioms\n"));
        } else {
            expected.push_str(&format!("'{n}' depends on axioms: [{}]\n", deps.join(", ")));
        }
    }
    assert_eq!(ax.out.replace("\r\n", "\n"), expected);
}
