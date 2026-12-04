//! Statement mutations of HilbertLiftCompletion (DER-9700) that must fail to compile.
//!
//! The 12 mutations below each make a theorem statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it. They cover the finite Cauchy-Schwarz inequality and its Lagrange
//! identity (M01, M02), zero padding (M03), Bessel truncation and its tail (M04, M05), the
//! norm chain (M06, M07) and the harmonic witness over the constructive rationals (M08 to
//! M12).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness {
    timeout: true,
    ..Harness::new("fm/lean/Math/WitnessedDifference/HilbertLiftCompletion.lean", "HilbertLiftCompletionMutant.lean")
};

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_cauchy_schwarz_bound_by_the_cross_term",
        "      isum n (fun i => a i * a i) * isum n (fun i => b i * b i) := by",
        "      isum n (fun i => a i * b i) := by",
    ),
    (
        "M02_lagrange_identity_with_a_sum_of_cross_products",
        "(a i * b j - a j * b i) * (a i * b j - a j * b i))) := by",
        "(a i * b j - a j * b i) * (a i * b j + a j * b i))) := by",
    ),
    (
        "M03_embedding_pairs_x_with_itself",
        "finInner (embed h x) (embed h y) = finInner x y",
        "finInner (embed h x) (embed h y) = finInner x x",
    ),
    (
        "M04_truncation_mass_dominates_full_mass",
        "seqInner (k + t) (trunc k f) (trunc k f) ≤ seqInner (k + t) f f := by",
        "seqInner (k + t) f f ≤ seqInner (k + t) (trunc k f) (trunc k f) := by",
    ),
    (
        "M05_tail_mass_is_a_sum",
        "      seqInner (k + t) f f - seqInner (k + t) (trunc k f) (trunc k f) := by",
        "      seqInner (k + t) f f + seqInner (k + t) (trunc k f) (trunc k f) := by",
    ),
    (
        "M06_sup_square_with_extra_sup",
        "supTo n f * supTo n f ≤ seqInner n f f := by",
        "supTo n f * supTo n f + supTo n f ≤ seqInner n f f := by",
    ),
    (
        "M07_l1_square_below_l2_square",
        "seqInner n f f ≤ l1To n f * l1To n f := by",
        "l1To n f * l1To n f ≤ seqInner n f f := by",
    ),
    (
        "M08_reciprocal_step_with_the_larger_reciprocal",
        "recip (q + 1) * recip (q + 1) + recip (q + 1) ≤ recip q",
        "recip (q + 1) * recip (q + 1) + recip q ≤ recip q",
    ),
    (
        "M09_harmonic_tail_with_the_head_reciprocal",
        "+ recip (p + k) ≤ recip p := by",
        "+ recip p ≤ recip p := by",
    ),
    (
        "M10_harmonic_square_distance_bounded_by_zero",
        "≤ recip (n - 1) - recip (m - 1) := by",
        "≤ recip (n - 1) - recip (n - 1) := by",
    ),
    (
        "M11_l2_cauchy_with_the_index_order_dropped",
        "(hM : 1 ≤ M) (hMn : M ≤ n)",
        "(hM : 1 ≤ M) (hMn : M ≤ m)",
    ),
    (
        "M12_l1_gap_of_one",
        "    half ≤ ql1dist (n + n) (harm (n + n)) (harm n) := by",
        "    frac 2 2 ≤ ql1dist (n + n) (harm (n + n)) (harm n) := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 12);
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail_parallel(MUTATIONS);
}
