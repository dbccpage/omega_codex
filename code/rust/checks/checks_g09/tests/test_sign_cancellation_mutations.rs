//! Statement mutations of `Computation.SignCancellation` (DER-12901) that must fail to compile.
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
        "M01_keep_weight_off_fixed_points",
        "def fixedPart (ι : α → α) (f : α → Int) (x : α) : Int := if ι x = x then f x else 0",
        "def fixedPart (ι : α → α) (f : α → Int) (x : α) : Int := if ι x = x then f x else f x - 1",
    ),
    (
        "M02_weight_preserved_not_reversed",
        "theorem involution_cancel (ι : α → α) (f : α → Int) (hinv : ∀ x, ι (ι x) = x)\n    (hrev : ∀ x, ι x ≠ x → f (ι x) = - f x) (l : List α)",
        "theorem involution_cancel (ι : α → α) (f : α → Int) (hinv : ∀ x, ι (ι x) = x)\n    (hrev : ∀ x, ι x ≠ x → f (ι x) = f x) (l : List α)",
    ),
    (
        "M03_count_off_by_one",
        "(l.map f).sum = (l.filter (fun x => ι x = x)).length := by",
        "(l.map f).sum = (l.filter (fun x => ι x = x)).length + 1 := by",
    ),
    (
        "M04_signed_sum_seven",
        "theorem cubic_signed_sum : (cube3.map cubicSign).sum = 6 := by decide",
        "theorem cubic_signed_sum : (cube3.map cubicSign).sum = 7 := by decide",
    ),
    (
        "M05_flip_everywhere_reverses",
        "theorem flip0_not_reversing : ¬ (∀ x, flip0 x ≠ x → cubicSign (flip0 x) = - cubicSign x) :=",
        "theorem flip0_not_reversing : (∀ x, flip0 x ≠ x → cubicSign (flip0 x) = - cubicSign x) :=",
    ),
    (
        "M06_erase_keeps_length",
        "theorem length_erase_mem : ∀ (l : List α) (a : α), a ∈ l → (l.erase a).length + 1 = l.length",
        "theorem length_erase_mem : ∀ (l : List α) (a : α), a ∈ l → (l.erase a).length = l.length",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/Computation/SignCancellation.lean", "SignCancellationMutant.lean") }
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
