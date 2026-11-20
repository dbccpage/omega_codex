//! The evidence_class of a DAG node is witnessed by its artifacts, never by metadata alone.
//! Each mutation below promotes or mislabels a real node; the class schema must name the
//! defect and the validator must refuse the DAG, and the unmutated DAG must pass.
//!
//! Against the Python original: the tests that drove the audit generator
//! (generate_tripartite_correspondence_audit) and the execution binding of Python checks
//! are not here; they belong with those two ports. The edited-source test presents the
//! edited bytes through `Source::with_override` in place of a linked copy of the checkout,
//! so the test of the linking helper is not carried either.

mod common;

use checks_g03::evidence_class::*;
use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::validate::{validate_dag_data, Options};
use common::*;

const FORMAL: &str = "FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY";
const ANCHORED: &str = "FTC-DISCRETIZATION-DEFECT-CARRIERS";
/// A computation that does not live in scripts/.
const MOVED_COMPUTATION: &str = "code/rust/src/checks/checks_g03/tests/test_check_ftc_python_slices.rs";

/// Pinned classes of the finite-to-continuum nodes: removing or changing a class is
/// detected, not only adding an unwitnessed one.
const PINNED_CLASSES: [(&str, &str); 8] = [
    ("FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY", FORMALLY_CORRESPONDENT),
    ("FTC-EXACT-CHARACTER-ORTHOGONALITY", FORMALLY_CORRESPONDENT),
    ("FTC-DYADIC-CHARACTER-SUM-STABILIZATION", FORMALLY_CORRESPONDENT),
    ("FTC-DYADIC-DUAL-THREADS-AND-INTEGER-NONSELECTION", FORMALLY_CORRESPONDENT),
    ("FTC-COCHAIN-SYMMETRY-PRESERVES-COCYCLES", FORMALLY_CORRESPONDENT),
    ("FTC-CERTIFIED-RATIONAL-INTERVAL-ENCLOSURES", LEAN_ANCHORED_COMPUTATIONAL_CHECK),
    ("FTC-DISCRETIZATION-DEFECT-CARRIERS", LEAN_ANCHORED_COMPUTATIONAL_CHECK),
    ("FTC-NEVILLE-EXTRAPOLATION-EXACTNESS", LEAN_ANCHORED_COMPUTATIONAL_CHECK),
];

fn artifacts<'a>(d: &'a mut J, code: &str) -> &'a mut J {
    node_by_code(d, code).get_mut("artifacts").unwrap()
}

fn all_problems(data: &J, src: &Source) -> String {
    let problems: Vec<String> = data.g("nodes").items().iter().flat_map(|n| evidence_class_problems(n, src)).collect();
    problems.join("; ")
}

/// The schema names the defect, and the validator refuses the DAG (for some defects an
/// earlier structural check of the validator fires first; either refusal is a refusal).
fn refused(mutate: impl FnOnce(&mut J), fragment: &str) {
    let mut data = canonical();
    mutate(&mut data);
    let problems = all_problems(&data, &Source::repo());
    assert!(problems.contains(fragment), "expected {fragment:?} in: {problems}");
    assert!(validate(&data).is_err());
}

fn class_of(n: &J) -> Option<&str> {
    n.get("evidence_class").and_then(J::as_str)
}

#[test]
fn canonical_classes_are_witnessed() {
    let data = canonical();
    let src = Source::repo();
    let mut classes: Vec<(String, String)> = Vec::new();
    for n in data.g("nodes").items() {
        if let Some(cls) = class_of(n) {
            assert_eq!(evidence_class_problems(n, &src), Vec::<String>::new(), "{}", n.g("id").repr());
            classes.push((n.g("code").as_str().unwrap().to_string(), cls.to_string()));
        }
    }
    let class = |code: &str| classes.iter().find(|(c, _)| c == code).map(|(_, v)| v.as_str());
    for allowed in ALLOWED {
        assert!(classes.iter().any(|(_, v)| v == allowed), "{allowed} is declared nowhere");
    }
    assert_eq!(class(FORMAL), Some(FORMALLY_CORRESPONDENT));
    assert_eq!(class(ANCHORED), Some(LEAN_ANCHORED_COMPUTATIONAL_CHECK));
}

#[test]
fn pinned_classes() {
    let data = canonical();
    let nodes = data.g("nodes").items();
    for (code, cls) in PINNED_CLASSES {
        let n = nodes.iter().find(|n| n.g("code").as_str() == Some(code)).unwrap_or_else(|| panic!("no node {code}"));
        assert_eq!(class_of(n), Some(cls), "{code}");
    }
    assert_eq!(nodes.iter().filter(|n| n.has("evidence_class")).count(), PINNED_CLASSES.len());
}

#[test]
fn check_roles_are_declared_not_inferred_from_directory() {
    // a computation moved out of scripts/ is still a computation
    assert_eq!(check_role(MOVED_COMPUTATION), COMPUTATIONAL);
    assert_eq!(check_role("code/rust/src/checks/checks_g05/src/bin/anything.rs"), COMPUTATIONAL);
    assert_eq!(check_role("code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs"), DAG_META);
    assert_eq!(check_role("code/rust/src/checks/checks_g08/tests/test_ftc_lean_mutations.rs"), LEAN_MUTATION);
    // a former Python path has no declared role any more
    assert_eq!(check_role("scripts/check_primitive_difference.py"), COMPUTATIONAL);
}

#[test]
fn computation_moved_to_tests_cannot_promote() {
    assert!(Source::repo().is_file(MOVED_COMPUTATION));
    refused(
        |d| {
            node_by_code(d, ANCHORED).set("evidence_class", J::s(FORMALLY_CORRESPONDENT));
            artifacts(d, ANCHORED).set("rust_checks", J::strs(&[MOVED_COMPUTATION]));
        },
        "rests on computational checks",
    );
}

#[test]
fn formal_with_any_extra_computation_refused() {
    refused(|d| list(artifacts(d, FORMAL), "rust_checks").push(J::s(MOVED_COMPUTATION)), "rests on computational checks");
}

#[test]
fn stale_receipt_hash_refused_in_schema() {
    // a receipt whose source_sha256 is not the bytes of the file it names
    let receipt = J::obj(vec![
        ("verified", J::Bool(true)),
        ("source", J::s("lean4/Fake.lean")),
        ("source_sha256", J::Str("0".repeat(64))),
        ("dependencies", J::obj(vec![("bogus", J::Arr(vec![]))])),
    ]);
    let src = Source::dir("no-such-root")
        .with_override("lean4/Fake.lean", "theorem bogus : True := by trivial\n")
        .with_override("receipt.json", receipt.dumps());
    let n = J::obj(vec![
        ("id", J::s("D1")),
        ("bucket", J::s("DERIVED")),
        ("evidence_class", J::s(FORMALLY_CORRESPONDENT)),
        (
            "artifacts",
            J::obj(vec![
                ("lean_file", J::s("lean4/Fake.lean")),
                ("lean_module", J::s("Fake")),
                ("receipt_json", J::s("receipt.json")),
                ("lean_theorems", J::strs(&["bogus"])),
                ("rust_checks", J::Arr(vec![])),
            ]),
        ),
    ]);
    let problems = evidence_class_problems(&n, &src);
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(problems[0].contains("stale receipt"));
}

#[test]
fn edited_lean_source_refuses_the_validator() {
    // a Lean source edited after its receipt was written
    let mut data = canonical();
    let lean_rel = artifacts(&mut data, FORMAL).g("lean_file").as_str().unwrap().to_string();
    let repo = Source::repo();
    let mut bytes = repo.read(&lean_rel).unwrap();
    // presenting the same bytes through an override changes nothing
    let same = Source::repo().with_override(&lean_rel, bytes.clone());
    assert!(validate_dag_data(&data, &same, Options::default()).is_ok());
    bytes.extend_from_slice(b"\n-- edited after the receipt was written\n");
    let edited = Source::repo().with_override(&lean_rel, bytes);
    let err = validate_dag_data(&data, &edited, Options::default()).unwrap_err();
    assert!(err.contains("SHA-256 mismatch"), "{err}");
    let formal = node_by_code(&mut data, FORMAL).clone();
    assert!(evidence_class_problems(&formal, &edited).join("; ").contains("stale receipt"));
    assert!(evidence_class_problems(&formal, &repo).is_empty());
}

#[test]
fn unknown_class_refused() {
    refused(|d| node_by_code(d, FORMAL).set("evidence_class", J::s("VERIFIED_BY_INSPECTION")), "not one of");
}

#[test]
fn anchored_check_cannot_promote_itself() {
    // the claim rests on a computational check: it is not the Lean statement
    refused(
        |d| node_by_code(d, ANCHORED).set("evidence_class", J::s(FORMALLY_CORRESPONDENT)),
        "rests on computational checks",
    );
}

#[test]
fn class_on_owed_node_refused() {
    refused(
        |d| {
            let owed = nodes(d).iter_mut().find(|n| n.g("bucket").as_str() == Some("OWED")).unwrap();
            owed.set("evidence_class", J::s(FORMALLY_CORRESPONDENT));
        },
        "only for DERIVED",
    );
}

#[test]
fn missing_receipt_refused() {
    refused(|d| artifacts(d, FORMAL).set("receipt_json", J::s("docs/no_such_receipt.json")), "does not exist");
}

#[test]
fn receipt_for_another_file_refused() {
    let mut data = canonical();
    let other = artifacts(&mut data, "FTC-EXACT-CHARACTER-ORTHOGONALITY").g("receipt_json").clone();
    refused(|d| artifacts(d, FORMAL).set("receipt_json", other), "is for");
}

#[test]
fn theorem_outside_receipt_refused() {
    refused(|d| list(artifacts(d, FORMAL), "lean_theorems").push(J::s("no_such_theorem")), "not in the receipt census");
}

#[test]
fn no_lean_theorems_refused() {
    refused(|d| artifacts(d, FORMAL).set("lean_theorems", J::Arr(vec![])), "at least one Lean theorem");
}

#[test]
fn anchored_without_computation_refused() {
    refused(
        |d| list(artifacts(d, ANCHORED), "rust_checks").retain(|c| c.as_str().is_some_and(|p| check_role(p) != COMPUTATIONAL)),
        "needs a computational check",
    );
}

#[test]
fn an_unwitnessed_class_is_an_error_and_an_absent_one_is_none() {
    let mut data = canonical();
    let src = Source::repo();
    let mut n = node_by_code(&mut data, ANCHORED).clone();
    assert_eq!(validated_evidence_class(&n, &src), Ok(Some(LEAN_ANCHORED_COMPUTATIONAL_CHECK.to_string())));
    n.set("evidence_class", J::s(FORMALLY_CORRESPONDENT));
    assert!(validated_evidence_class(&n, &src).is_err());
    let plain = J::obj(vec![("id", J::s("X")), ("bucket", J::s("DERIVED"))]);
    assert_eq!(validated_evidence_class(&plain, &src), Ok(None));
}
