//! Statement mutations of BooleFromDifference that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement or a fixture so that the statement
//! becomes false. A mutation that still compiles means the theorem did not carry the content it
//! claims. Gated like the other real-Lean mutation tests; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("lean4/Computation/BooleFromDifference.lean", "BooleFromDifferenceMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_budget_base_too_small",
        "  | 0 => 3\n",
        "  | 0 => 2\n",
    ),
    (
        "M2_budget_step_too_small",
        "  | n + 1 => 2 * budget n + 7",
        "  | n + 1 => 2 * budget n + 6",
    ),
    (
        "M3_xor_form_expresses_and",
        "theorem and_not_xor_expressible : ¬ ∃ p : XorForm 2",
        "theorem and_not_xor_expressible : ∃ p : XorForm 2",
    ),
    (
        "M4_affine_law_drops_third",
        "  ∀ x y z, f (xor3 x y z) = Bool.xor (Bool.xor (f x) (f y)) (f z)",
        "  ∀ x y z, f (xor3 x y z) = Bool.xor (f x) (f y)",
    ),
    (
        "M5_monotone_expresses_not",
        "    ¬ ∃ p : MonoForm 1, ∀ x, p.eval x = !(x 0) := by",
        "    ∃ p : MonoForm 1, ∀ x, p.eval x = !(x 0) := by",
    ),
    (
        "M6_counterpart_is_identity",
        "(x : α) : toBool a (c x) = !(toBool a x) := by",
        "(x : α) : toBool a (c x) = toBool a x := by",
    ),
    (
        "M7_shannon_swaps_branches",
        "    f x = ((x 0 && f (cons true (fun i => x i.succ))) ||",
        "    f x = ((x 0 && f (cons false (fun i => x i.succ))) ||",
    ),
    (
        "M8_mux_selects_wrong",
        "    (mux s a b).eval x = (if s.eval x then a.eval x else b.eval x) := by",
        "    (mux s a b).eval x = (if s.eval x then b.eval x else a.eval x) := by",
    ),
    (
        "M9_reversible_reads_not_f",
        "    (revEmbed f (x, false)).2 = f x := by",
        "    (revEmbed f (x, false)).2 = !(f x) := by",
    ),
    (
        "M10_budget_closed_wrong",
        "theorem budget_closed (n : Nat) : budget n = 10 * 2 ^ n - 7 := by",
        "theorem budget_closed (n : Nat) : budget n = 10 * 2 ^ n - 6 := by",
    ),
    (
        "M11_mux_selector_swapped",
        "  .nand (.nand s a) (.nand (.nand s s) b)",
        "  .nand (.nand s b) (.nand (.nand s s) a)",
    ),
    (
        "M12_revEmbed_drops_xor",
        "  (p.1, Bool.xor p.2 (f p.1))",
        "  (p.1, f p.1)",
    ),
    (
        "M13_boole_complement_wrong",
        "    (a && !a) = false ∧ (a || !a) = true ∧",
        "    (a && !a) = false ∧ (a || !a) = false ∧",
    ),
    (
        "M14_two_slot_counterexample_flipped",
        "    toBool (0 : Nat) ((fun n => n + 1) 1) ≠ !(toBool (0 : Nat) 1) := by decide",
        "    toBool (0 : Nat) ((fun n => n + 1) 1) = !(toBool (0 : Nat) 1) := by decide",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}
