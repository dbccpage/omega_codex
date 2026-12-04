//! Statement mutations of DropOneImports that must fail to compile
//! (port of tests/test_drop_one_imports_mutations.py; the table is
//! data/drop_one_imports_mutations.json).
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. The module imports ClassicalCorner and
//! ComponentQuantum; each copy is compiled with `lake env lean` in a temporary directory,
//! so the module itself need not be a build root and the repository source is never
//! written.
//!
//! Every mutation names the declaration where the first compile error must land, and how
//! its falsity is shown ("decide", or "refute" with a counterexample from a fixture; see
//! the library module).
//!
//! The three tests that run Lean are gated by OMEGA_TEST_LEAN_MUTATIONS=1, like the other
//! real-Lean mutation tests. The table checks (pairing, anchors, marker) read files only
//! and always run.

use checks_g06::gate_mutation_controls::statement_mutations::{lean_mutations_enabled, MutationSet};
use checks_g06::gate_mutation_controls::support::count_occurrences;

const SKIP: &str = "skipped: set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations";

fn table() -> MutationSet {
    MutationSet::drop_one_imports()
}

#[test]
fn test_table_is_the_python_table() {
    let t = table();
    assert_eq!(t.source, "fm/lean/Math/WitnessedDifference/DropOneImports.lean");
    assert_eq!(t.end_marker, "end WitnessedDifference.DropOneImports");
    assert_eq!(t.mutant_file, "DropOneImportsMutant.lean");
    assert_eq!(
        t.declaration_prefixes,
        ["private theorem", "theorem", "def", "abbrev", "example", "instance", "structure", "macro", "scoped instance"]
    );
    assert_eq!(t.mutations.len(), 31);
    assert_eq!(t.mutations.iter().filter(|m| m.kind == "decide").count(), 6);
    assert_eq!(t.refutations.len(), 25);
    assert_eq!(t.mutations[0].label, "M1_identity_root_dropped");
    assert_eq!(t.mutations[30].label, "M31_scaled_hadamard_not_unitary");
    assert!(t.mutations.iter().all(|m| m.old != m.new));
}

#[test]
fn test_every_refute_mutation_has_a_refutation() {
    let errors = table().pairing_errors();
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn test_anchors_and_marker_occur_once() {
    let t = table();
    let original = t.original().unwrap();
    assert_eq!(count_occurrences(&original, &t.end_marker), 1);
    let errors = t.anchor_errors(&original);
    assert!(errors.is_empty(), "{errors:?}");
    // Every mutant differs from the original.
    assert!(t.mutants(&original).iter().all(|(_, text)| *text != original));
}

#[test]
fn test_original_compiles() {
    if !lean_mutations_enabled() {
        eprintln!("{SKIP}");
        return;
    }
    let t = table();
    let result = t.compile(&t.original().unwrap()).unwrap();
    assert_eq!(result.returncode, 0, "{}", result.output());
}

#[test]
fn test_refutations_compile() {
    if !lean_mutations_enabled() {
        eprintln!("{SKIP}");
        return;
    }
    let t = table();
    let text = t.with_refutations(&t.original().unwrap()).unwrap();
    let result = t.compile(&text).unwrap();
    let output = result.output();
    assert_eq!(result.returncode, 0, "{output}");
    assert!(!output.contains("sorry"), "{output}");
    assert_eq!(count_occurrences(&output, "error"), 0, "{output}");
}

#[test]
fn test_mutations_fail_at_the_mutated_statement() {
    if !lean_mutations_enabled() {
        eprintln!("{SKIP}");
        return;
    }
    let t = table();
    let faults = t.mutation_faults(&t.original().unwrap()).unwrap();
    assert!(faults.is_empty(), "{faults:#?}");
}
