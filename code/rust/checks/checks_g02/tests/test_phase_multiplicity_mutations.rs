//! Statement mutations of PhaseMultiplicity that must fail to compile.
//!
//! Each mutation changes a definition, a bound, a theorem statement or a negative fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. What is checked is only that `lean` exits nonzero on
//! the mutant; where the error lands is not inspected.
//!
//! The two tests that run Lean are gated by OMEGA_TEST_LEAN_MUTATIONS=1, like the other
//! real-Lean mutation tests; without it they print a SKIP line and return. The module
//! imports WitnessedDifference.GaussianIntQuantumReadout, so the library build must exist
//! under .lake/build/lib/lean. Mutants are written to a temporary directory, never to the
//! repository source.
//!
//! Ported from tests/test_phase_multiplicity_mutations.py. Added: the anchor test, which
//! needs no Lean and always runs.

use checks_g02::tempdir::TempDir;
use codex_check_common::{repo_path, repo_root};
use std::process::Command;

const SOURCE: &str = "fm/lean/Math/WitnessedDifference/PhaseMultiplicity.lean";

/// (label, text in the source, replacement).
const MUTATIONS: &[(&str, &str, &str)] = &[
    (
        "M1_bound_off_by_one",
        "    (hs : Separates N r ps) : ps.length ≤ N / 2 + 1 := by\n",
        "    (hs : Separates N r ps) : ps.length ≤ N / 2 := by\n",
    ),
    (
        "M2_realizable_threshold",
        "(hN : 0 < N) : Realizable N k ↔ 2 * k - 2 ≤ N := by\n",
        "(hN : 0 < N) : Realizable N k ↔ 2 * k - 3 ≤ N := by\n",
    ),
    (
        "M3_signs_carry_three",
        "theorem signs_iff {k : Nat} : Realizable 2 k ↔ k ≤ 2 :=\n",
        "theorem signs_iff {k : Nat} : Realizable 2 k ↔ k ≤ 3 :=\n",
    ),
    (
        "M4_three_needs_three",
        "theorem three_needs_four {N : Nat} : Realizable N 3 ↔ 4 ≤ N := by\n",
        "theorem three_needs_four {N : Nat} : Realizable N 3 ↔ 3 ≤ N := by\n",
    ),
    (
        "M5_orbit_fibre_is_fixed_point_only",
        "(rep N j = rep N j' ↔ j' = j ∨ j' = neg N j)) :=\n",
        "(rep N j = rep N j' ↔ j' = j)) :=\n",
    ),
    (
        "M6_finite_order_too_small",
        "  ⟨2 * k + 1, by omega, (realizable_iff (by omega)).mpr (by omega)⟩\n",
        "  ⟨k + 1, by omega, (realizable_iff (by omega)).mpr (by omega)⟩\n",
    ),
    (
        "M7_fixture_identity_invariant",
        "    ¬ Invariant 4 (fun j => (j : Int)) ∧\n",
        "    Invariant 4 (fun j => (j : Int)) ∧\n",
    ),
    (
        "M8_mu4_middle_value",
        "      mix (gone, gone) = 4 ∧ mix (gone, gi) = 2 ∧ mix (gone, gneg gone) = 0 := by\n",
        "      mix (gone, gone) = 4 ∧ mix (gone, gi) = 3 ∧ mix (gone, gneg gone) = 0 := by\n",
    ),
    (
        "M9_order_four_boundary",
        "theorem order_four_boundary : Realizable 4 3 ∧ ¬ Realizable 4 4 := by\n",
        "theorem order_four_boundary : Realizable 4 3 ∧ ¬ Realizable 4 3 := by\n",
    ),
    (
        "M10_orbit_count_overshoots",
        "    (∀ m, m ≤ N / 2 → ∃ j, j < N ∧ rep N j = m) ∧\n",
        "    (∀ m, m ≤ N / 2 + 1 → ∃ j, j < N ∧ rep N j = m) ∧\n",
    ),
    (
        "M11_representative_too_small",
        "    (∀ j, j < N → rep N j ≤ N / 2) ∧\n",
        "    (∀ j, j < N → rep N j < N / 2) ∧\n",
    ),
];

fn lean_mutations_enabled(test: &str) -> bool {
    if std::env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() == Ok("1") {
        return true;
    }
    println!("SKIP {test}: set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations");
    false
}

fn original() -> String {
    std::fs::read_to_string(repo_path(SOURCE)).expect("PhaseMultiplicity.lean")
}

/// Compile one text with `lean`; returns (success, stdout + stderr).
fn compile(text: &str) -> (bool, String) {
    let tmp = TempDir::new("omega-phase-mutant-").expect("temporary directory");
    let path = tmp.path().join("PhaseMultiplicityMutant.lean");
    std::fs::write(&path, text.as_bytes()).expect("write mutant");
    let root = repo_root();
    let out = Command::new("lean")
        .arg(&path)
        .current_dir(&root)
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .output()
        .expect("lean on PATH");
    let text = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.success(), text)
}

#[test]
fn test_every_anchor_occurs_once_and_changes_the_source() {
    let original = original();
    let mut labels = std::collections::BTreeSet::new();
    for (label, old, new) in MUTATIONS {
        assert!(labels.insert(label), "duplicate label {label}");
        assert_eq!(original.matches(old).count(), 1, "{label}");
        assert_ne!(old, new, "{label}");
    }
    assert_eq!(MUTATIONS.len(), 11);
}

#[test]
fn test_original_compiles() {
    if !lean_mutations_enabled("test_original_compiles") {
        return;
    }
    let (ok, output) = compile(&original());
    assert!(ok, "{output}");
}

#[test]
fn test_mutations_fail_to_compile() {
    if !lean_mutations_enabled("test_mutations_fail_to_compile") {
        return;
    }
    let original = original();
    let mut survivors = Vec::new();
    for (label, old, new) in MUTATIONS {
        assert_eq!(original.matches(old).count(), 1, "{label}");
        let (ok, _) = compile(&original.replacen(old, new, 1));
        if ok {
            survivors.push(*label);
        }
    }
    assert!(survivors.is_empty(), "still compile: {survivors:?}");
}
