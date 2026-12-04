//! Statement mutations of `WitnessedDifference.SequentialRetention` (DER-11010) that must fail
//! to compile.
//!
//! Each row makes a definition, a headline statement or a fixture false: label, text to
//! replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_a_proper_summary_may_merge_a_conflict",
        "∀ b b', Conflict X O₁ O₂ q b b' → τ b ≠ τ b'",
        "∀ b b', Conflict X O₁ O₂ q b b' → τ b = τ b'",
    ),
    (
        "M02_joint_determination_forbids_every_conflict",
        "JointlyDetermined X O₁ O₂ q ↔ ∀ b, ¬ Conflict X O₁ O₂ q b b := by",
        "JointlyDetermined X O₁ O₂ q ↔ ∀ b b', ¬ Conflict X O₁ O₂ q b b' := by",
    ),
    (
        "M03_joint_determination_makes_every_summary_adequate",
        "(τ' : β → η) (σ : η → ζ) (h : Adequate X O₁ O₂ q (fun b => σ (τ' b))) :",
        "(τ' : β → η) (σ : η → ζ) (h : JointlyDetermined X O₁ O₂ q) :",
    ),
    (
        "M04_parity_survives_forgetting_the_bit",
        "theorem parity_keep_bit : Adequate bits2 Prod.fst Prod.snd parity (fun b => b) := by decide",
        "theorem parity_keep_bit : Adequate bits2 Prod.fst Prod.snd parity (fun _ => true) := by decide",
    ),
    (
        "M05_constant_summary_with_a_report_that_does_not_repeat",
        "def diag3 : List (Fin 3 × Fin 3) := [(0, 0), (1, 1), (2, 2)]",
        "def diag3 : List (Fin 3 × Fin 3) := [(0, 0), (1, 0), (2, 2)]",
    ),
    (
        "M06_pentagon_coloured_with_two_adjacent_equal",
        "  | _ => 2",
        "  | _ => 0",
    ),
    (
        "M07_a_path_is_two_colourable",
        "(3, 3), (3, 4), (4, 4), (4, 0)]",
        "(3, 3), (3, 4), (4, 4)]",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/SequentialRetention.lean", "SequentialRetentionMutant.lean")
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 7);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
