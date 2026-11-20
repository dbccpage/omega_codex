//! Statement mutations of `Reasoning.ObservationIdentity` (DER-13001) that must fail to compile.
//!
//! Each row lets a tag, a relay, an unbound report or a second predicate count, or drops a
//! hypothesis: label, text to replace, replacement. A mutant that still compiles means the
//! binding did no work.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_the_tag_is_the_observation",
        "def origin (r : Report) : Option Nat := r.lineage.getLast?",
        "def origin (r : Report) : Option Nat := some r.tag",
    ),
    (
        "M02_the_first_relay_is_the_origin",
        "def origin (r : Report) : Option Nat := r.lineage.getLast?",
        "def origin (r : Report) : Option Nat := r.lineage.head?",
    ),
    (
        "M03_an_empty_span_binds",
        "  | some (a, b) => decide (a < b)",
        "  | some (a, b) => decide (a ≤ b)",
    ),
    (
        "M04_any_predicate_counts",
        "def about (s p : Nat) (r : Report) : Bool := r.subject == s && r.predicate == p",
        "def about (s p : Nat) (r : Report) : Bool := r.subject == s",
    ),
    (
        "M05_relay_invariance_without_a_lineage",
        "(rs : List Report) (h : r.lineage ≠ []) :\n    witnessCount s p (relay a r :: rs)",
        "(rs : List Report) :\n    witnessCount s p (relay a r :: rs)",
    ),
    (
        "M06_duplicates_counted",
        "  | x :: l => if l.contains x then dd l else x :: dd l",
        "  | x :: l => x :: dd l",
    ),
    (
        "M07_six_names_six_witnesses",
        "theorem six_names_one_witness : witnessCount 1 2 sixNames = 1 := by decide",
        "theorem six_names_one_witness : witnessCount 1 2 sixNames = 6 := by decide",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/Reasoning/ObservationIdentity.lean", "ObservationIdentityMutant.lean") }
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
