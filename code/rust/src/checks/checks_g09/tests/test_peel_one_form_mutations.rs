//! Statement mutations of `Computation.PeelOneForm` (DER-11000) that must fail to compile.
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
        "M01_a_cut_costs_no_form",
        "Peel T (fun x => S x && !T p q x) k → Peel T S (k + 1)",
        "Peel T (fun x => S x && !T p q x) k → Peel T S k",
    ),
    (
        "M02_one_form_more_than_the_budget",
        "∃ fs : List (V → Bool), fs.length ≤ k ∧",
        "∃ fs : List (V → Bool), fs.length ≤ k + 1 ∧",
    ),
    (
        "M03_exchange_drops_two_forms",
        "∃ fs' : List (V → Bool), fs'.length < fs.length ∧",
        "∃ fs' : List (V → Bool), fs'.length + 1 < fs.length ∧",
    ),
    (
        "M04_one_monomial_needs_no_form",
        "theorem det3_peel_one : Peel det3 whole 1 := by",
        "theorem det3_peel_one : Peel det3 whole 0 := by",
    ),
    (
        "M05_one_form_does_not_suffice",
        "theorem det3_not_valid_zero : ¬ Valid F3 det3 whole 0 := by",
        "theorem det3_not_valid_zero : ¬ Valid F3 det3 whole 1 := by",
    ),
    (
        "M06_row_need_not_vanish_on_the_null_set",
        "T v z w = true ∧ ∀ x, K x = true → T v z x = false := by",
        "T v z w = true ∧ ∀ x, S x = true → T v z x = false := by",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/Computation/PeelOneForm.lean", "PeelOneFormMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 6);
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
