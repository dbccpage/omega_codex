//! Statement mutations of `WitnessedDifference.DisjointAdditiveGauge` (DER-11040) that must fail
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
        "M01_weights_dropped_from_the_conclusion",
        "    ∀ n, f (trunc n x) = sumTo n fun i => ((x i).natAbs : Int) * f (single i 1) := by",
        "    ∀ n, f (trunc n x) = sumTo n fun i => ((x i).natAbs : Int) := by",
    ),
    (
        "M02_unweighted_l1_without_equal_unit_gauges",
        "    (hhom : AxisHomogeneous f) (n : Nat) (hsym : ∀ i, i < n → f (single i 1) = 1)",
        "    (hhom : AxisHomogeneous f) (n : Nat) (hsym : ∀ i, i < n → f (single i 1) = f (single i 1))",
    ),
    (
        "M03_additive_on_every_pair",
        "def Disjoint (x y : Vec) : Prop := ∀ i, x i = 0 ∨ y i = 0",
        "def Disjoint (x y : Vec) : Prop := ∀ i, x i = 0 ∨ y i = 0 ∨ True",
    ),
    (
        "M04_weighted_gauge_is_l1_on_the_second_axis",
        "theorem weighted_is_not_l1 : weighted (single 1 1) = 2 ∧ l1 2 (single 1 1) = 1 := by decide",
        "theorem weighted_is_not_l1 : weighted (single 1 1) = 1 ∧ l1 2 (single 1 1) = 1 := by decide",
    ),
    (
        "M05_homogeneity_without_the_absolute_value",
        "  ∀ k c, f (single k c) = (c.natAbs : Int) * f (single k 1)",
        "  ∀ k c, f (single k c) = c * f (single k 1)",
    ),
    (
        "M06_gauge_at_zero_is_one",
        "theorem gauge_zero (f : Vec → Int) (hadd : DisjointAdditive f) : f zero = 0 := by",
        "theorem gauge_zero (f : Vec → Int) (hadd : DisjointAdditive f) : f zero = 1 := by",
    ),
    (
        "M07_truncation_keeps_the_next_entry_twice",
        "    trunc (k + 1) x = add (trunc k x) (single k (x k)) := by",
        "    trunc (k + 1) x = add (trunc k x) (single k (x k + x k)) := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/DisjointAdditiveGauge.lean", "DisjointAdditiveGaugeMutant.lean")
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
