//! Statement mutations of `WitnessedDifference.MixingClassification` (DER-12301) that must fail
//! to compile.
//!
//! Each row makes a definition, a hypothesis or a conclusion false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_scale_three",
        "    (x : P) (hx : 0 < u x + v x) : p = 2 * q := by",
        "    (x : P) (hx : 0 < u x + v x) : p = 3 * q := by",
    ),
    (
        "M02_classification_drops_zero_branch",
        "        (p = 2 * q ∨ (A = 0 ∧ D = 0 ∧ C = 0)) := by",
        "        (p = 2 * q) := by",
    ),
    (
        "M03_psd_bound_halved",
        "    (∀ z, 0 ≤ qf A D C z) ↔ 0 ≤ A ∧ 0 ≤ C ∧ D * D ≤ 4 * A * C := by",
        "    (∀ z, 0 ≤ qf A D C z) ↔ 0 ≤ A ∧ 0 ≤ C ∧ D * D ≤ 2 * A * C := by",
    ),
    (
        "M04_quarter_turn_forgets_cross_term",
        "    (∀ z, qf A D C (rot z) = qf A D C z) ↔ A = C ∧ D = 0 := by",
        "    (∀ z, qf A D C (rot z) = qf A D C z) ↔ A = C := by",
    ),
    (
        "M05_finite_tests_suffice",
        "      (∀ s ∈ S, KeepsAt u v 2 1 s.1 s.2) ∧ ∃ a b, ¬ KeepsAt u v 2 1 a b := by",
        "      (∀ s ∈ S, KeepsAt u v 2 1 s.1 s.2) ∧ ∀ a b, KeepsAt u v 2 1 a b := by",
    ),
    (
        "M06_global_extension_nonnegative",
        "    f (1, -2) = -1 := by",
        "    f (1, -2) = 0 := by",
    ),
    (
        "M07_anisotropic_is_the_norm",
        "theorem anisotropic_not_norm : ¬ ∃ w : Int, ∀ z, qf 1 0 2 z = w * norm z := by",
        "theorem anisotropic_not_norm : ¬ ∃ w : Int, ∀ z, qf 1 0 1 z = w * norm z := by",
    ),
    (
        "M08_mixing_is_a_shear",
        "  q * (u (padd a b) + v (psub a b)) = p * (u a + v b)",
        "  q * (u (padd a b) + v b) = p * (u a + v b)",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("lean4/WitnessedDifference/MixingClassification.lean", "MixingClassificationMutant.lean")
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 8);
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
