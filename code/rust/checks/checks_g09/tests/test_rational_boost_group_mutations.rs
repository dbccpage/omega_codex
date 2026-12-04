//! Statement mutations of `WitnessedDifference.RationalBoostGroup` (DER-12600) that must fail
//! to compile.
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
        "M01_composition_time_coefficient_sign",
        "def compose (a b c d : Q) : Q × Q := (a * c + b * d, a * d + b * c)",
        "def compose (a b c d : Q) : Q × Q := (a * c - b * d, a * d + b * c)",
    ),
    (
        "M02_inverse_without_reversing_speed",
        "theorem compose_inverse {a b : Q} (h : Normalized a b) : compose a (-b) a b = (1, 0)",
        "theorem compose_inverse {a b : Q} (h : Normalized a b) : compose a b a b = (1, 0)",
    ),
    (
        "M03_doppler_factors_add",
        "doppler (compose a b c d).1 (compose a b c d).2 = doppler a b * doppler c d := by",
        "doppler (compose a b c d).1 (compose a b c d).2 = doppler a b + doppler c d := by",
    ),
    (
        "M04_wrong_half_in_speed_coefficient",
        "def fromDoppler (k : Q) : Q × Q := ((k + k⁻¹) / 2, (k - k⁻¹) / 2)",
        "def fromDoppler (k : Q) : Q × Q := ((k + k⁻¹) / 2, (k - k⁻¹) / 3)",
    ),
    (
        "M05_conjugate_is_the_factor_not_its_inverse",
        "theorem conjugate_eq_inv {a b : Q} (h : Normalized a b) : a - b = (doppler a b)⁻¹ := by",
        "theorem conjugate_eq_inv {a b : Q} (h : Normalized a b) : a - b = doppler a b := by",
    ),
    (
        "M06_negative_factor_keeps_time_direction",
        "theorem fromDoppler_time_positive {k : Q} (hk : 0 < k) : 0 < (fromDoppler k).1 := by",
        "theorem fromDoppler_time_positive {k : Q} (hk : k < 0) : 0 < (fromDoppler k).1 := by",
    ),
    (
        "M07_three_fifths_twice_wrong_speed",
        "    compose (5 / 4) (3 / 4) (5 / 4) (3 / 4) = (17 / 8, 15 / 8) := by decide +kernel",
        "    compose (5 / 4) (3 / 4) (5 / 4) (3 / 4) = (17 / 8, 13 / 8) := by decide +kernel",
    ),
    (
        "M08_unnormalized_pair_closed",
        "theorem compose_norm (a b c d : Q) :\n    (compose a b c d).1 * (compose a b c d).1 - (compose a b c d).2 * (compose a b c d).2 =\n      (a * a - b * b) * (c * c - d * d) := by",
        "theorem compose_norm (a b c d : Q) :\n    (compose a b c d).1 * (compose a b c d).1 - (compose a b c d).2 * (compose a b c d).2 =\n      (a * a - b * b) + (c * c - d * d) := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/RationalBoostGroup.lean", "RationalBoostGroupMutant.lean")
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
