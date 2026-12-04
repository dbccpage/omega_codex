//! Statement mutations of CycleL1Minimum that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/CycleL1Minimum.lean", "CycleL1MinimumMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_cobd_sum_nonzero",
        "theorem cobd_sum_zero (k : Nat) (u : Nat → Int) :\n    sumOver (List.range k) (cobd k u) = 0 := by",
        "theorem cobd_sum_zero (k : Nat) (u : Nat → Int) :\n    sumOver (List.range k) (cobd k u) = 1 := by",
    ),
    (
        "M2_lower_bound_drops_nonneg",
        "    (hmin0 : 0 ≤ wmin) (hmin : ∀ e, e < k → wmin ≤ w e) (u : Nat → Int) :\n    wmin * qabs (hol k c) ≤ cost k w c u := by",
        "    (hmin : ∀ e, e < k → wmin ≤ w e) (u : Nat → Int) :\n    wmin * qabs (hol k c) ≤ cost k w c u := by",
    ),
    (
        "M3_attained_off_by_one",
        "    cost k w c (concPot k c j) = w j * qabs (hol k c) := by",
        "    cost k w c (concPot k c j) = w j * qabs (hol k c) + 1 := by",
    ),
    (
        "M4_minimum_drops_lightest_edge",
        "(hmin : ∀ e, e < k → wmin ≤ w e) (hj : j < k) (hwj : w j = wmin) :",
        "(hmin : ∀ e, e < k → wmin ≤ w e) (hj : j < k) :",
    ),
    (
        "M5_unique_residual_drops_index_bound",
        "    (hj : j < k) (hw0 : 0 ≤ w j) (hlight",
        "    (hw0 : 0 ≤ w j) (hlight",
    ),
    (
        "M6_unique_residual_drops_nonneg_weight",
        "    (hj : j < k) (hw0 : 0 ≤ w j) (hlight",
        "    (hj : j < k) (hlight",
    ),
    (
        "M7_unit_minimum_strengthened",
        "    (∀ u, qabs (hol k c) ≤ cost k (fun _ => 1) c u) ∧",
        "    (∀ u, qabs (hol k c) + 1 ≤ cost k (fun _ => 1) c u) ∧",
    ),
    (
        "M8_cobd_sign_plus",
        "def cobd (k : Nat) (u : Nat → Int) (e : Nat) : Int := u ((e + 1) % k) - u (e % k)",
        "def cobd (k : Nat) (u : Nat → Int) (e : Nat) : Int := u ((e + 1) % k) + u (e % k)",
    ),
    (
        "M9_concentration_potential_shifted",
        "fun e => sumOver (List.range e) (fun i => c i - (if i = j then hol k c else 0))",
        "fun e => sumOver (List.range e) (fun i => c i - (if i = j then hol k c + 1 else 0))",
    ),
    (
        "M10_triangle_claim_changed",
        "def triC : Nat → Int := pot [1, 3, 0]",
        "def triC : Nat → Int := pot [1, 3, 1]",
    ),
    (
        "M11_c4_claim_flipped",
        "def c4Declared : Nat → Int := pot [2, -3, 5, 7]",
        "def c4Declared : Nat → Int := pot [2, -3, 5, 8]",
    ),
    (
        "M12_cut_cost_wrong",
        "theorem cut_cost : cost 3 wCut triC cutPot = 8 := by decide",
        "theorem cut_cost : cost 3 wCut triC cutPot = 9 := by decide",
    ),
    (
        "M13_conservation_failure_reversed",
        "theorem c4_dual_conservation_fails : c4Div (pot [-1, -1, -1, 0]) 0 ≠ 0 := by decide",
        "theorem c4_dual_conservation_fails : c4Div (pot [-1, -1, -1, 0]) 0 = 0 := by decide",
    ),
    (
        "M14_margin_drops_nonneg_weight",
        "theorem margin_le_dirDeriv (L : List Coord) (hw : ∀ c ∈ L, 0 ≤ c.wt) :\n    sumOver L termM ≤ sumOver L termD :=\n  sumOver_le L termM termD (fun c hc => term_le c (hw c hc))",
        "theorem margin_le_dirDeriv (L : List Coord) :\n    sumOver L termM ≤ sumOver L termD :=\n  sumOver_le L termM termD (fun c hc => term_le c (by decide))",
    ),
    (
        "M15_dual_pairing_wrong",
        "    sumOver (List.range 4) (fun e => pot [-1, -1, -1, 1] e * c4Declared e) = 3 := by\n  refine",
        "    sumOver (List.range 4) (fun e => pot [-1, -1, -1, 1] e * c4Declared e) = 4 := by\n  refine",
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
