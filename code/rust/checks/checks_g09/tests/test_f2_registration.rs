//! DER-9127 registration of the unchanged, scoped F2 interval proof.
//! Enable the Lean replay with --include-ignored; ordinary execution is custody only.
use checks_g09::lean_mutation::Harness;
use codex_check_common::{repo_root, sha256_hex};
use serde_json::{json, Value};
use std::collections::BTreeSet;

const DIR: &str = "dag/derivations/09_information/f2_interval_registration";
const SOURCE: &str = "dag/derivations/09_information/f2_interval_domain/IntervalDomain.lean";
const MODULE: &str = "dag.derivations.09_information.f2_interval_domain.IntervalDomain";
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.ActivationScore"),
    timeout: true,
    ..Harness::new(SOURCE, "F2Registration.lean")
};
fn read(path: &str) -> String {
    std::fs::read_to_string(repo_root().join(path))
        .unwrap()
        .replace("\r\n", "\n")
}
fn data(path: &str) -> Value {
    serde_json::from_str(&read(path)).unwrap()
}
fn hash(path: &str) -> String {
    sha256_hex(&std::fs::read(repo_root().join(path)).unwrap())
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
    let r = data(&format!("{DIR}/lean.json"));
    let m = data(&format!("{DIR}/registration.json"));
    assert_eq!(m["registered_der_node"], "DER-9127");
    assert_eq!(m["module"], MODULE);
    for flag in [
        "complete_f2_import",
        "lggr_deletion_eligible",
        "default_lake_root",
    ] {
        assert_eq!(m[flag], false, "{flag}");
    }
    assert_eq!(
        hash(m["historical_manifest"].as_str().unwrap()),
        m["historical_manifest_sha256"]
    );
    assert_eq!(hash(&format!("{DIR}/lean.json")), m["receipt_sha256"]);
    assert_eq!(
        hash(&format!("{DIR}/theorem_types.txt")),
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
    assert_eq!(n["artifacts"]["receipt_json"], format!("{DIR}/lean.json"));
    assert_eq!(n["artifacts"]["lean_theorems"], json!(ns));
    for (from, kind) in [
        ("OWE-01", "requires_admission"),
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
        read(&format!("{DIR}/theorem_types.txt"))
    );
    let mut text = H.original();
    for n in &ns {
        text.push_str(&format!("\n#print axioms {n}\n"));
    }
    let ax = H.compile(&text);
    assert!(ax.ok(), "{}", ax.out);
    let receipt = data(&format!("{DIR}/lean.json"));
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
