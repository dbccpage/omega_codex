//! Statement mutations of `Computation.CheckSearchCost` (DER-12900) that must fail to compile.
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
        "M01_final_compare_is_free",
        "def checkBudget (R L s t n : Nat) : Nat := n * moveBudget R L (s + n * L) + t + 1",
        "def checkBudget (R L s t n : Nat) : Nat := n * moveBudget R L (s + n * L) + t",
    ),
    (
        "M02_rule_lookup_is_free",
        "def moveBudget (R L a : Nat) : Nat := R + 1 + 2 * a + 2 * L",
        "def moveBudget (R L a : Nat) : Nat := R + 2 * a + 2 * L",
    ),
    (
        "M03_a_move_never_lengthens_the_word",
        "(h : applyMove RL w m = some w') : w'.length ≤ w.length + L := by",
        "(h : applyMove RL w m = some w') : w'.length ≤ w.length := by",
    ),
    (
        "M04_cubic_constant_four",
        "(ht : t ≤ N) (hn : n ≤ N) : checkBudget R L s t n ≤ 5 * ((N + 1) * (N + 1) * (N + 1)) := by",
        "(ht : t ≤ N) (hn : n ≤ N) : checkBudget R L s t n ≤ 4 * ((N + 1) * (N + 1) * (N + 1)) := by",
    ),
    (
        "M05_search_skips_the_last_offset",
        "(blindSearch RL s t B n).2 ≤ (RL.length * (B + 1)) ^ n := by",
        "(blindSearch RL s t B n).2 ≤ (RL.length * B) ^ n := by",
    ),
    (
        "M06_refusal_stops_early",
        "blindSearch swapRules [1, 2, 2, 2] [2, 1, 2, 2] 3 3 = (none, 64) := by",
        "blindSearch swapRules [1, 2, 2, 2] [2, 1, 2, 2] 3 3 = (none, 63) := by",
    ),
    (
        "M07_found_on_an_earlier_try",
        "= (some [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], 311) := by",
        "= (some [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], 310) := by",
    ),
    (
        "M08_found_certificate_is_shorter",
        "Reach (inRules RL) s t ∧ c.length = n :=",
        "Reach (inRules RL) s t ∧ c.length < n :=",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/Computation/CheckSearchCost.lean", "CheckSearchCostMutant.lean") }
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
