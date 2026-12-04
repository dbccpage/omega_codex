//! Statement mutations of PathAction (DER-343) that must fail to compile.
//!
//! The 16 mutations below each make a definition or a theorem statement false: label, text
//! to replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it. None removes a hypothesis by name, so none is rejected only because
//! an identifier is missing. They cover the pairing (M01 to M04), the additive action (M05 to
//! M08) and the phase (M09 to M16).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/PathAction.lean", "PathActionMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_pairing_counts_the_path_twice",
        "    duration wt (push r p) = duration (pull r wt) p := by",
        "    duration wt (push r p) + duration wt (push r p) = duration (pull r wt) p := by",
    ),
    (
        "M02_unmoved_value_gives_the_same_number",
        "    duration lop (push flip up) ≠ duration lop up := by decide",
        "    duration lop (push flip up) = duration lop up := by decide",
    ),
    (
        "M03_difference_on_a_step_reversed",
        "      (FinitePath.cons s (FinitePath.nil b)) = f b - f a :=",
        "      (FinitePath.cons s (FinitePath.nil b)) = f a - f b :=",
    ),
    (
        "M04_total_kept_with_an_empty_premise",
        "(keep : ∀ {a b : V} (s : N a b), wt (r.step s) = wt s)",
        "(keep : ∀ {a b : V} (s : N a b), wt s = wt s)",
    ),
    (
        "M05_joining_keeps_the_first_action_only",
        "    action cost (append p q) = action cost p + action cost q :=",
        "    action cost (append p q) = action cost p :=",
    ),
    (
        "M06_additive_without_the_join_law",
        "    F (append p q) = F p + F q",
        "    F (append p q) = F (append p q)",
    ),
    (
        "M07_cost_does_not_tell_the_paths_apart",
        "action lop up = 1 ∧ action lop round = 2 := by decide",
        "action lop up = 1 ∧ action lop round = 1 := by decide",
    ),
    (
        "M08_fixture_cost_is_a_difference",
        "    ¬ ∀ {x y : Bool} (s : Any x y), lop s = f y - f x := by",
        "    ∀ {x y : Bool} (s : Any x y), lop s = f y - f x := by",
    ),
    (
        "M09_phase_reads_the_quotient",
        "    C.pow z s = C.pow z (s % n) := by",
        "    C.pow z s = C.pow z (s / n) := by",
    ),
    (
        "M10_phase_is_one_unit_ahead_of_the_action",
        "    pathPhase C z cost p = C.pow z (action cost p) := by",
        "    pathPhase C z cost p = C.pow z (action cost p + 1) := by",
    ),
    (
        "M11_phase_agrees_under_the_wrong_modulus",
        "    (h : action cost p % n = action cost q % n) :",
        "    (h : action cost p % (n + 1) = action cost q % (n + 1)) :",
    ),
    (
        "M12_three_units_to_the_sign_turn",
        "theorem sign_turn : intPhases.pow (-1) 2 = 1 := by decide",
        "theorem sign_turn : intPhases.pow (-1) 3 = 1 := by decide",
    ),
    (
        "M13_odd_action_has_sign_one",
        "    (action cost p % 2 = 1 → pathPhase intPhases (-1) cost p = -1) := by",
        "    (action cost p % 2 = 1 → pathPhase intPhases (-1) cost p = 1) := by",
    ),
    (
        "M14_integer_turn_is_one_only",
        "    z = 1 ∨ z = -1 := by\n  cases n with",
        "    z = 1 := by\n  cases n with",
    ),
    (
        "M15_phase_gives_back_the_action",
        "intPhases.pow (-1) 0 = intPhases.pow (-1) 2 ∧ (0 : Nat) ≠ 2 := by",
        "intPhases.pow (-1) 0 = intPhases.pow (-1) 1 ∧ (0 : Nat) ≠ 1 := by",
    ),
    (
        "M16_fixture_cost_is_zero_everywhere",
        "if x = false ∧ y = true then 1 else 0",
        "if x = false ∧ y = true then 0 else 0",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 16);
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
