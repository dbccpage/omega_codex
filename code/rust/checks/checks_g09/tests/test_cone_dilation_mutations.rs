//! Statement mutations of `WitnessedDifference.ConeDilation` (DER-12601) that must fail to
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
        "M01_interval_scales_by_l_not_l_squared",
        "squaredInterval (dilate L t x).1 (dilate L t x).2 = (L * L) * squaredInterval t x := by",
        "squaredInterval (dilate L t x).1 (dilate L t x).2 = L * squaredInterval t x := by",
    ),
    (
        "M02_negative_dilation_keeps_the_future_cone",
        "theorem dilate_keeps_cone {L t x : Q} (hL : 0 < L)",
        "theorem dilate_keeps_cone {L t x : Q} (hL : L < 0)",
    ),
    (
        "M03_only_identity_keeps_the_interval",
        "      L * L = 1 := by\n  constructor",
        "      L = 1 := by\n  constructor",
    ),
    (
        "M04_cone_determines_interval",
        "FutureCausal 1 0 ∧ FutureCausal 2 0 ∧ squaredInterval 1 0 ≠ squaredInterval 2 0 := by",
        "FutureCausal 1 0 ∧ FutureCausal 2 0 ∧ squaredInterval 1 0 = squaredInterval 2 0 := by",
    ),
    (
        "M05_fixture_spacelike_interval_unscaled",
        "squaredInterval (dilate 2 1 2).1 (dilate 2 1 2).2 = -12 ∧",
        "squaredInterval (dilate 2 1 2).1 (dilate 2 1 2).2 = -3 ∧",
    ),
    (
        "M06_dilation_leaves_space_alone",
        "def dilate (L t x : Q) : Q × Q := (L * t, L * x)",
        "def dilate (L t x : Q) : Q × Q := (L * t, x)",
    ),
    (
        "M07_every_nonzero_dilation_is_no_boost",
        "theorem dilate_not_boost {L a b : Q} (hL : L * L ≠ 1) (hab : Normalized a b) :",
        "theorem dilate_not_boost {L a b : Q} (hL : L ≠ 0) (hab : Normalized a b) :",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/ConeDilation.lean", "ConeDilationMutant.lean") }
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
