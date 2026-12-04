//! Statement mutations of `WitnessedDifference.AreaSpectrumLadder` (DER-12701) that must fail to
//! compile.
//!
//! Each row makes a definition or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_casimir_off_by_one",
        "theorem casimir_on_ladder (n k : Int) : ladder n k + k * k + 2 * k = n * (n + 2) := by",
        "theorem casimir_on_ladder (n k : Int) : ladder n k + k * k + 2 * k = n * (n + 2) + 1 := by",
    ),
    (
        "M02_ladder_coefficient_without_the_shift",
        "def ladder (n k : Int) : Int := (n - k) * (n + k + 2)",
        "def ladder (n k : Int) : Int := (n - k) * (n + k)",
    ),
    (
        "M03_commutator_halved",
        "theorem ladder_commutator (n k : Int) : ladder n (k - 2) - ladder n k = 4 * k := by",
        "theorem ladder_commutator (n k : Int) : ladder n (k - 2) - ladder n k = 2 * k := by",
    ),
    (
        "M04_smallest_level_two",
        "theorem area2_values : area2 0 = 0 ∧ area2 1 = 3 ∧ area2 2 = 8 ∧ area2 3 = 15 := by decide",
        "theorem area2_values : area2 0 = 0 ∧ area2 1 = 2 ∧ area2 2 = 8 ∧ area2 3 = 15 := by decide",
    ),
    (
        "M05_even_spacing",
        "theorem area2_gap (n : Nat) : area2 (n + 1) = area2 n + (2 * n + 3) := by",
        "theorem area2_gap (n : Nat) : area2 (n + 1) = area2 n + 3 := by",
    ),
    (
        "M06_zero_level_is_not_a_square",
        "theorem area2_not_square (n r : Nat) (hn : 1 ≤ n) : r * r ≠ area2 n := by",
        "theorem area2_not_square (n r : Nat) (hn : 0 ≤ n) : r * r ≠ area2 n := by",
    ),
    (
        "M07_top_weight_not_killed",
        "theorem ladder_ends (n : Int) : ladder n n = 0 ∧ ladder n (-n - 2) = 0 := by",
        "theorem ladder_ends (n : Int) : ladder n n = 1 ∧ ladder n (-n - 2) = 0 := by",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/AreaSpectrumLadder.lean", "AreaSpectrumLadderMutant.lean") }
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
