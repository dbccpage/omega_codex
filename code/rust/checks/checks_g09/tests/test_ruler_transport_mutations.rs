//! Statement mutations of `WitnessedDifference.RulerTransport` (DER-12703) that must fail to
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
        "M01_readout_sees_the_source_onsite_term",
        "plaq (fun a b => c a b + f a + h b + e) x y u v = plaq c x y u v := by",
        "plaq (fun a b => c a b + f a + h b + e) x y u v = plaq c x y u v + f x - f y := by",
    ),
    (
        "M02_relabel_on_one_end_only",
        "plaq (fun a b => c (σ a) (σ b)) x y u v = plaq c (σ x) (σ y) (σ u) (σ v) := rfl",
        "plaq (fun a b => c (σ a) (σ b)) x y u v = plaq c (σ x) (σ y) u v := rfl",
    ),
    (
        "M03_bilinear_readout_without_the_scale",
        "plaq (fun a b => k * φ a * ψ b) x y u v = k * (φ x - φ y) * (ψ u - ψ v) := by",
        "plaq (fun a b => k * φ a * ψ b) x y u v = (φ x - φ y) * (ψ u - ψ v) := by",
    ),
    (
        "M04_quadratic_readout_wrong_sign",
        "      = -2 * a * ((x - y) * (u - v)) := by",
        "      = 2 * a * ((x - y) * (u - v)) := by",
    ),
    (
        "M05_plaquette_drops_a_corner",
        "def plaq (c : Int → Int → Int) (x y u v : Int) : Int := c x u - c x v - c y u + c y v",
        "def plaq (c : Int → Int → Int) (x y u v : Int) : Int := c x u - c x v - c y u",
    ),
    (
        "M06_witness_claimed_affine",
        "theorem z5_witness_not_affine : isAffine 5 z5Witness = false := by decide",
        "theorem z5_witness_not_affine : isAffine 5 z5Witness = true := by decide",
    ),
    (
        "M07_witness_swapped_for_a_doubling",
        "def z5Witness : List Nat := [0, 2, 1, 3, 4]",
        "def z5Witness : List Nat := [0, 2, 4, 1, 3]",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/WitnessedDifference/RulerTransport.lean", "RulerTransportMutant.lean") }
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
