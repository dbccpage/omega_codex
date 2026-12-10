//! Tests for the tri-partite audit builder (the Python script had none of its own). The
//! steps that belong to other checks are supplied by a stub, so these tests cover this
//! module only: facets, classification, the Rust-mechanization rule and the refusals.

use checks_g04::pyjson::{self, obj, s, J};
use checks_g04::tripartite::{
    build_audit, check_hygiene, generate, verify_rust_mechanization, AuditDeps, Options,
    REQUIRED_RUST_FILES, REQUIRED_RUST_SYMBOLS, RUST_RECEIPT_REL, RUST_MECHANIZED_LEAN_MODULES,
};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

struct Stub {
    validate: Result<(), String>,
}

impl AuditDeps for Stub {
    fn validate_dag(&self, _: &J, _: &Path) -> Result<(), String> {
        self.validate.clone()
    }
    fn node_gated_execution(&self, _: &J, _: &[J], _: &Path) -> Result<(String, Vec<J>), String> {
        Ok(("NONE".into(), vec![]))
    }
    fn validated_evidence_class(&self, node: &J, _: &Path) -> Result<Option<String>, String> {
        Ok(node.at("evidence_class").as_str().map(str::to_string))
    }
    fn execute_computational_checks(&self, _: &J, _: &Path, _: &mut BTreeMap<String, J>) -> Result<Vec<J>, String> {
        Ok(vec![obj(vec![("check", s("code/rust/src/checks/k/src/bin/check_a.rs")), ("status", s("COMPUTATIONAL_CHECK_EXECUTED_AND_BOUND"))])])
    }
}

fn strs(items: &[&str]) -> J {
    J::Arr(items.iter().map(|x| s(*x)).collect())
}

fn node(id: &str, bucket: &str, status: &str, lean: Option<&str>, checks: &[&str], rust_modules: &[&str]) -> J {
    let mut arts = vec![("rust_checks", strs(checks)), ("doc_refs", strs(&["docs/a.md"])), ("rust_modules", strs(rust_modules))];
    if let Some(m) = lean {
        arts.push(("lean_file", s(format!("lean4/{m}.lean"))));
        arts.push(("lean_module", s(m)));
        arts.push(("receipt_json", s("docs/a_verification.json")));
        arts.push(("lean_theorems", strs(&["A.t"])));
    }
    obj(vec![
        ("id", s(id)),
        ("code", s(format!("CODE-{id}"))),
        ("bucket", s(bucket)),
        ("layer", s("L0")),
        ("title", s(format!("Title of {id}"))),
        ("status_detail", s(status)),
        ("artifacts", obj(arts)),
        ("research_map_refs", strs(&["N00"])),
    ])
}

/// A three-node repository: DER-A perfected, DER-B conditional on the open bridge OWE-C.
fn fixture(name: &str, extra_title: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("checks_g04_tripartite_{}_{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for dir in ["dag", "docs", "lean4", "code/rust/src/checks/k/src/bin", "code/rust"] {
        std::fs::create_dir_all(root.join(dir)).unwrap();
    }
    for (rel, text) in [
        ("docs/a.md", "prose"),
        ("lean4/A.lean", "theorem t : True := trivial"),
        ("code/rust/src/checks/k/src/bin/check_a.rs", "fn main() {}"),
        ("code/rust/src/a.rs", "pub fn a() {}"),
        ("docs/a_verification.json", r#"{"verified": true, "allowed_axioms": ["propext"]}"#),
    ] {
        std::fs::write(root.join(rel), text).unwrap();
    }
    let mut a = node("DER-A", "DERIVED", "LEAN4_AND_RUST_VERIFIED", Some("A"), &["code/rust/src/checks/k/src/bin/check_a.rs"], &["code/rust/src/a.rs", "code/rust/src/missing.rs"]);
    a.set("title", s(format!("Title of DER-A{extra_title}")));
    let dag = obj(vec![
        (
            "nodes",
            J::Arr(vec![
                a,
                node("DER-B", "DERIVED", "DERIVED_CONDITIONALLY", Some("A"), &["code/rust/src/checks/k/src/bin/check_a.rs"], &["code/rust/src/missing.rs"]),
                node("OWE-C", "OWED", "OPEN_PROOF_OBLIGATION", None, &[], &["code/rust/src/a.rs"]),
            ]),
        ),
        ("edges", J::Arr(vec![obj(vec![("from", s("OWE-C")), ("to", s("DER-B")), ("kind", s("supplies_terms"))])])),
        ("lean_inventory", J::Arr(vec![obj(vec![("module", s("A")), ("receipt", s("docs/a_verification.json")), ("theorems_checked", J::Int(1))])])),
    ]);
    std::fs::write(root.join("dag/derivation_dag.json"), pyjson::dumps(&dag, pyjson::indent(1))).unwrap();
    root
}

fn node_of<'a>(audit: &'a J, id: &str) -> &'a J {
    audit.at("nodes").arr().iter().find(|n| n.at("id").as_str() == Some(id)).unwrap()
}

#[test]
fn classification_and_facets_on_a_small_dag() {
    let root = fixture("classes", "");
    let (audit, md) = build_audit(&root, &Stub { validate: Ok(()) }, &Options::default()).unwrap();
    assert_eq!(audit.at("perfected_nodes").str_list(), ["DER-A"]);
    assert_eq!(audit.at("conditionally_perfected_nodes").str_list(), ["DER-B"]);
    assert_eq!(audit.at("non_perfected_nodes").str_list(), ["OWE-C"]);
    let a = node_of(&audit, "DER-A");
    assert_eq!(a.at("facets").at("lean_4").at("status").as_str(), Some("VERIFIED"));
    assert_eq!(a.at("facets").at("lean_4").at("zero_classical_choice"), &J::Bool(true));
    assert_eq!(a.at("facets").at("mechanization").at("execution_status").as_str(), Some("NOT_EXECUTED_BY_AUDIT"));
    assert_eq!(a.at("facets").at("mechanization").at("ungated_execution_evidence").as_str(), Some("NONE_RECORDED"));
    let b = node_of(&audit, "DER-B");
    assert_eq!(b.at("admissions_and_bridges").at("open_bridge_dependencies").str_list(), ["OWE-C"]);
    assert!(b.at("non_perfection_reasons").arr()[0].as_str().unwrap().starts_with("Conditional on terms supplied by OWE-C."));
    let c = node_of(&audit, "OWE-C");
    assert_eq!(c.at("non_perfection_reasons").str_list().len(), 3);
    assert!(md.contains("| `DER-A` | `CODE-DER-A` | `L0` | `A` | 1 | `code/rust/src/checks/k/src/bin/check_a.rs` | `docs/a.md` |"));
    assert!(md.contains("| **Total DAG Nodes** | **3** | 100.0% |"));
    assert!(md.contains("| **Perfected Nodes** | **1** | 33.3% |"));
    assert!(md.ends_with("(Human-readable report)\n"));
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn rust_modules_on_disk_count_as_rust_mechanization() {
    let root = fixture("rust_modules", "");
    let (audit, _) = build_audit(&root, &Stub { validate: Ok(()) }, &Options::default()).unwrap();
    // the kernel receipt is absent in the fixture, so the fixed module list contributes nothing
    assert_eq!(audit.at("summary").at("rust_verified"), &J::Bool(false));
    assert_eq!(audit.at("summary").at("facet_counts").at("rust_mechanized"), &J::Int(2));
    let mech = |id: &str| node_of(&audit, id).at("facets").at("mechanization").clone();
    // DER-A: one of its two listed paths exists
    assert_eq!(mech("DER-A").at("rust_mechanization"), &obj(vec![("rust_modules", strs(&["code/rust/src/a.rs"]))]));
    assert_eq!(mech("DER-A").at("language").as_str(), Some("rust"));
    // DER-B: its only listed path is missing
    assert!(mech("DER-B").at("rust_mechanization").is_null());
    assert_eq!(mech("DER-B").at("language").as_str(), Some("rust"));
    // OWE-C: no check script, but a present Rust module is still reported
    assert_eq!(mech("OWE-C").at("status").as_str(), Some("MISSING"));
    assert_eq!(mech("OWE-C").at("language").as_str(), Some("rust"));
    assert_eq!(mech("OWE-C").at("rust_mechanization").at("rust_modules").str_list(), ["code/rust/src/a.rs"]);
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn rust_only_nodes_are_listed_without_inventing_lean_coverage() {
    for count in [0usize, 1, 2] {
        let root = fixture(&format!("rust_only_{count}"), "");
        let path = root.join("dag/derivation_dag.json");
        let mut dag = pyjson::parse(&std::fs::read_to_string(&path).unwrap()).unwrap();
        let mut nodes = dag.at("nodes").arr().to_vec();
        for id in ["DER-R1", "DER-R2"].iter().take(count) {
            nodes.push(node(id, "DERIVED", "RUST_VERIFIED", None,
                &["code/rust/src/checks/k/src/bin/check_a.rs"], &[]));
        }
        dag.set("nodes", J::Arr(nodes));
        std::fs::write(&path, pyjson::dumps(&dag, pyjson::indent(2))).unwrap();
        let (audit, md) = build_audit(&root, &Stub { validate: Ok(()) }, &Options::default()).unwrap();
        assert!(md.contains(&format!("DERIVED nodes without Lean formalization: {count} (")));
        assert!(!md.contains("1 DERIVED node (`DER-20`) lacks"));
        assert!(!md.contains("to achieve"));
        for id in ["DER-R1", "DER-R2"].iter().take(count) {
            let n = node_of(&audit, id);
            assert_eq!(n.at("classification").as_str(), Some("NON_PERFECTED"));
            assert_eq!(n.at("facets").at("mechanization").at("execution_status").as_str(), Some("NOT_EXECUTED_BY_AUDIT"));
            assert!(n.at("non_perfection_reasons").str_list().iter().any(|s| s.contains("not their execution")));
            assert!(md.contains(id));
        }
        std::fs::remove_dir_all(root).unwrap();
    }
}

#[test]
fn a_failing_validator_refuses_the_audit_and_nothing_is_written() {
    let root = fixture("refused", "");
    let deps = Stub { validate: Err("stale receipt".into()) };
    assert_eq!(build_audit(&root, &deps, &Options::default()).unwrap_err(), "stale receipt");
    assert!(generate(&root, &deps).is_err());
    assert!(!root.join("dag/tripartite_correspondence_audit.json").exists());
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn strict_rust_refuses_without_the_kernel_receipt() {
    let root = fixture("strict", "");
    let err = build_audit(&root, &Stub { validate: Ok(()) }, &Options { strict_rust: true, ..Options::default() }).unwrap_err();
    assert!(err.starts_with("Rust mechanization verification failed: Missing or empty Rust file: code/rust/Cargo.toml"), "{err}");
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn a_missing_registered_check_refuses_the_audit() {
    let root = fixture("missing_check", "");
    std::fs::remove_file(root.join("code/rust/src/checks/k/src/bin/check_a.rs")).unwrap();
    let err = build_audit(&root, &Stub { validate: Ok(()) }, &Options::default()).unwrap_err();
    assert_eq!(err, "Missing Rust checks for node DER-A: ['code/rust/src/checks/k/src/bin/check_a.rs']");
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn hygiene_refuses_a_forbidden_word_in_the_documents() {
    assert!(check_hygiene("an improved audit", "x").is_ok());
    let err = check_hygiene("this Proves it", "x.md").unwrap_err();
    assert!(err.starts_with("Claim Hygiene forbidden term 'Proves' detected in x.md:"), "{err}");
    // a forbidden word in a DAG title reaches both documents
    let root = fixture("hygiene", " clearly");
    let (audit, md) = build_audit(&root, &Stub { validate: Ok(()) }, &Options::default()).unwrap();
    assert!(check_hygiene(&pyjson::dumps(&audit, pyjson::COMPACT), "json").is_err());
    assert!(check_hygiene(&md, "md").is_ok(), "the title of a perfected node is not printed in the report");
    std::fs::remove_dir_all(&root).unwrap();
}

// ---------------------------------------------------------------- parity with the Python generator

struct Recorded(J);

impl Recorded {
    fn of(&self, node: &J) -> &J {
        self.0.at("nodes").at(node.at("id").as_str().unwrap_or(""))
    }
}

impl AuditDeps for Recorded {
    fn validate_dag(&self, _: &J, _: &Path) -> Result<(), String> {
        Ok(())
    }
    fn node_gated_execution(&self, node: &J, _: &[J], _: &Path) -> Result<(String, Vec<J>), String> {
        let g = self.of(node).at("gated").arr();
        Ok((g[0].as_str().unwrap().to_string(), g[1].arr().to_vec()))
    }
    fn validated_evidence_class(&self, node: &J, _: &Path) -> Result<Option<String>, String> {
        Ok(self.of(node).at("evidence_class").as_str().map(str::to_string))
    }
    fn execute_computational_checks(&self, node: &J, _: &Path, _: &mut BTreeMap<String, J>) -> Result<Vec<J>, String> {
        Ok(self.of(node).at("computational_execution").arr().to_vec())
    }
}

/// Byte parity with the Python generator on the real DAG. Needs a directory, named by
/// OMEGA_G04_TRIPARTITE_PARITY, holding the Python outputs `tri_py.json`, `tri_py.md` and
/// the recorded results of its four imported steps `tri_hooks.json`; skipped otherwise
/// (the Python side cannot be produced from Rust).
#[test]
fn parity_with_recorded_python_run() {
    let Ok(dir) = std::env::var("OMEGA_G04_TRIPARTITE_PARITY") else {
        eprintln!("skipped: OMEGA_G04_TRIPARTITE_PARITY is not set");
        return;
    };
    let read = |name: &str| std::fs::read_to_string(Path::new(&dir).join(name)).unwrap();
    let deps = Recorded(pyjson::parse(&read("tri_hooks.json")).unwrap());
    let (audit, md) = build_audit(&codex_check_common::repo_root(), &deps, &Options::default()).unwrap();
    let (got, want) = (pyjson::dumps(&audit, pyjson::indent(2)), read("tri_py.json"));
    if got != want {
        let at = got.lines().zip(want.lines()).position(|(a, b)| a != b).unwrap_or(0);
        panic!("JSON differs at line {}:\n rust   {:?}\n python {:?}", at + 1, got.lines().nth(at), want.lines().nth(at));
    }
    if md != read("tri_py.md") {
        let want = read("tri_py.md");
        let at = md.lines().zip(want.lines()).position(|(a, b)| a != b).unwrap_or(0);
        panic!("Markdown differs at line {}:\n rust   {:?}\n python {:?}", at + 1, md.lines().nth(at), want.lines().nth(at));
    }
}

fn write_bound_kernel_fixture(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("checks_g04_rust_bound_{}_{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let mut sha_entries: Vec<(&'static str, J)> = Vec::new();
    for rel in REQUIRED_RUST_FILES {
        let full = root.join(rel);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        let body = if rel == "code/rust/lib.rs" {
            REQUIRED_RUST_SYMBOLS.join("\n") + "\n"
        } else {
            format!("# fixture content for {rel}\n")
        };
        std::fs::write(&full, body.as_bytes()).unwrap();
        sha_entries.push((rel, s(&codex_check_common::sha256_hex(body.as_bytes()))));
    }
    let receipt = obj(vec![
        ("verified", J::Bool(true)),
        ("authority_effect", s("None")),
        ("debug_tests_passed", J::Bool(true)),
        ("release_tests_passed", J::Bool(true)),
        ("file_sha256", obj(sha_entries)),
    ]);
    let receipt_path = root.join(RUST_RECEIPT_REL);
    std::fs::create_dir_all(receipt_path.parent().unwrap()).unwrap();
    std::fs::write(&receipt_path, pyjson::dumps(&receipt, pyjson::indent(2))).unwrap();
    root
}

#[test]
fn rust_mechanization_positive_control_accepts_all_bound_files() {
    let root = write_bound_kernel_fixture("pos");
    let info = match verify_rust_mechanization(
        &root,
        &Options {
            rust_dir: Some(root.join("code/rust")),
            strict_rust: true,
            ..Options::default()
        },
    ) {
        Ok(info) => info,
        Err(err) => panic!("complete 8-file bound receipt must validate: {err}"),
    };
    assert!(info.verified);
    for name in ["PrimitiveDifference", "Aleph.«0.0.2.1.0.PrimitiveDifference»",
                 "MinimalSeparation", "Aleph.«0.1.4.0.0.SeparationProgress»"] {
        assert!(RUST_MECHANIZED_LEAN_MODULES.contains(&name));
    }
    assert!(info.errors.is_empty(), "{:?}", info.errors);
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn rust_mechanization_negative_controls_detect_single_file_mutation() {
    for (idx, target) in [
        "code/rust/Cargo.toml",
        "code/rust/Cargo.lock",
    ]
    .iter()
    .enumerate()
    {
        let root = write_bound_kernel_fixture(&format!("neg_{idx}"));
        std::fs::write(root.join(target), b"# mutated single bound file\n").unwrap();
        let err = match verify_rust_mechanization(
            &root,
            &Options {
                rust_dir: Some(root.join("code/rust")),
                strict_rust: true,
                ..Options::default()
            },
        ) {
            Ok(_) => panic!("mutating {target} must fail strict verification"),
            Err(err) => err,
        };
        assert!(err.contains("SHA-256 digest mismatch"), "mutating {target} gave unexpected err: {err}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    let root = write_bound_kernel_fixture("neg_receipt_hash");
    let rec_path = root.join(RUST_RECEIPT_REL);
    let orig = std::fs::read_to_string(&rec_path).unwrap();
    let expected_first_hash = codex_check_common::sha256_hex(b"# fixture content for code/rust/Cargo.toml\n");
    let tampered = orig.replacen(&expected_first_hash, &"f".repeat(64), 1);
    assert_ne!(tampered, orig);
    std::fs::write(&rec_path, tampered).unwrap();
    let err = match verify_rust_mechanization(
        &root,
        &Options {
            rust_dir: Some(root.join("code/rust")),
            strict_rust: true,
            ..Options::default()
        },
    ) {
        Ok(_) => panic!("tampered file_sha256 digest must fail strict verification"),
        Err(err) => err,
    };
    assert!(err.contains("SHA-256 digest mismatch"), "{err}");
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn live_repository_kernel_receipt_validates_strictly() {
    let root = codex_check_common::repo_root();
    let info = match verify_rust_mechanization(
        &root,
        &Options {
            strict_rust: true,
            ..Options::default()
        },
    ) {
        Ok(info) => info,
        Err(err) => panic!("live rust_kernels_verification.json must strictly validate all 8 bound files: {err}"),
    };
    assert!(info.verified);
    assert!(info.errors.is_empty(), "{:?}", info.errors);
}
