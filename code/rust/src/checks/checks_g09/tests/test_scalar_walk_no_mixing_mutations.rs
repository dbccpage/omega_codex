//! Statement mutations of `WitnessedDifference.ScalarWalkNoMixing` (DER-12602) that must fail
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
        "M01_no_mixing_already_at_p_3",
        "theorem no_mixing {a b c : G} {p : Int} (hp : 5 ≤ p)",
        "theorem no_mixing {a b c : G} {p : Int} (hp : 3 ≤ p)",
    ),
    (
        "M02_light_cone_one_sided",
        "(∀ j : Int, -(n : Int) ≤ j → j ≤ n → f (x + j) = g (x + j)) →",
        "(∀ j : Int, -(n : Int) ≤ j → j ≤ 0 → f (x + j) = g (x + j)) →",
    ),
    (
        "M03_two_terms_may_survive",
        "(b = gzero ∧ c = gzero) ∨ (a = gzero ∧ c = gzero) ∨ (a = gzero ∧ b = gzero) := by\n  rcases",
        "(b = gzero ∧ c = gzero) ∨ (a = gzero ∧ c = gzero) := by\n  rcases",
    ),
    (
        "M04_surviving_norm_two",
        "    (gnorm a + gnorm b) + gnorm c = 1 := by",
        "    (gnorm a + gnorm b) + gnorm c = 2 := by",
    ),
    (
        "M05_walk_reads_two_sites_away",
        "gadd (gadd (gmul a (f (x - 1))) (gmul b (f x))) (gmul c (f (x + 1)))",
        "gadd (gadd (gmul a (f (x - 1))) (gmul b (f x))) (gmul c (f (x + 2)))",
    ),
    (
        "M06_shift_runs_backwards",
        "iter a gzero gzero n f x = gmul (gpow a n) (f (x - n))",
        "iter a gzero gzero n f x = gmul (gpow a n) (f (x + n))",
    ),
    (
        "M07_periodicity_without_periodic_data",
        "theorem iter_periodic (a b c : G) (p : Int) (n : Nat) (f : Int → G)\n    (hf : ∀ x, f (x + p) = f x) :",
        "theorem iter_periodic (a b c : G) (p : Int) (n : Nat) (f : Int → G) :",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("lean4/WitnessedDifference/ScalarWalkNoMixing.lean", "ScalarWalkNoMixingMutant.lean")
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
