//! Statement mutations of ForcedSignSlackness that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports Obstruction; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/ForcedSignSlackness.lean", "ForcedSignSlacknessMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_term_bound_loosened",
        "(hp : qabs p ≤ q) : 0 ≤ term q p x",
        "(hp : qabs p ≤ q + 1) : 0 ≤ term q p x",
    ),
    (
        "M2_forced_sign_drops_denominator",
        "P e = q * sgn (h e) := by\n  intro e he hne",
        "P e = sgn (h e) := by\n  intro e he hne",
    ),
    (
        "M3_sgn_flipped",
        "def sgn (x : Int) : Int := if x < 0 then -1 else 1",
        "def sgn (x : Int) : Int := if x < 0 then 1 else -1",
    ),
    (
        "M4_mass_bound_raised",
        "(hne : ∃ e ∈ es, h e ≠ 0) : q ≤ l1 es P",
        "(hne : ∃ e ∈ es, h e ≠ 0) : q + 1 ≤ l1 es P",
    ),
    (
        "M5_support_bound_raised",
        "q * suppCount es h ≤ l1 es P",
        "q * suppCount es h + 1 ≤ l1 es P",
    ),
    (
        "M6_trace_gap_factor_two",
        "= 4 * (sumSq es a * sumSq es b - pair es a b * pair es a b) := by\n  rw [sumSq_sub",
        "= 2 * (sumSq es a * sumSq es b - pair es a b * pair es a b) := by\n  rw [sumSq_sub",
    ),
    (
        "M7_cauchy_gap_positive",
        "0 ≤ sumSq es a * sumSq es b - pair es a b * pair es a b := by",
        "1 ≤ sumSq es a * sumSq es b - pair es a b * pair es a b := by",
    ),
    (
        "M8_support_fixture_count",
        "suppCount [0, 1, 2] hTwoOneOne = 3",
        "suppCount [0, 1, 2] hTwoOneOne = 2",
    ),
    (
        "M9_rational_fixture_residual",
        "(fun e => if e = 0 then 3 else 0) = 0",
        "(fun e => if e = 0 then 3 else 1) = 0",
    ),
    (
        "M10_mass_drops_support",
        "(hs : slack es q P h = 0) (hne : ∃ e ∈ es, h e ≠ 0) : q ≤ l1 es P",
        "(hs : slack es q P h = 0) : q ≤ l1 es P",
    ),
    (
        "M11_slack_eq_sign",
        "slack es q P h = q * l1 es h - pair es P h",
        "slack es q P h = q * l1 es h + pair es P h",
    ),
    (
        "M12_trace_drops_equal_norm",
        "(a b : E → Int)\n    (hq : sumSq es a = sumSq es b) :\n    sumSq es (fun e => a e - b e)",
        "(a b : E → Int) :\n    sumSq es (fun e => a e - b e)",
    ),
    (
        "M13_l1_scale_signed",
        "= qabs c * l1 es v",
        "= c * l1 es v",
    ),
    (
        "M14_forced_sign_drops_bound",
        "(bounded : ∀ e ∈ es, qabs (P e) ≤ q) (hs : slack es q P h = 0) :\n    ∀ e ∈ es, h e ≠ 0 →",
        "(hs : slack es q P h = 0) :\n    ∀ e ∈ es, h e ≠ 0 →",
    ),
    (
        "M15_term_without_abs",
        "def term (q p x : Int) : Int := q * qabs x - p * x",
        "def term (q p x : Int) : Int := q * x - p * x",
    ),
    (
        "M16_unbounded_term_fixture",
        "theorem unbounded_term_negative : term 1 2 1 < 0",
        "theorem unbounded_term_negative : term 2 2 1 < 0",
    ),
    (
        "M17_slack_strictly_positive",
        "(bounded : ∀ e ∈ es, qabs (P e) ≤ q) : 0 ≤ slack es q P h := by",
        "(bounded : ∀ e ∈ es, qabs (P e) ≤ q) : 0 < slack es q P h := by",
    ),
    (
        "M18_term_zero_drops_abs",
        "∀ e ∈ es, P e * h e = q * qabs (h e) := by",
        "∀ e ∈ es, P e * h e = q * h e := by",
    ),
    (
        "M19_weight_scale_signed",
        "qabs (c * v x) * l1 es v = qabs (v x)",
        "(c * v x) * l1 es v = qabs (v x)",
    ),
    (
        "M20_scale_increase_drops_factor",
        "(hc : 1 < qabs c) (hv : 0 < l1 es v)",
        "(hv : 0 < l1 es v)",
    ),
    (
        "M21_support_attained_wrong",
        "2 * suppCount [0, 1, 2] hSupp = 4",
        "2 * suppCount [0, 1, 2] hSupp = 6",
    ),
    (
        "M22_mass_attained_wrong",
        "l1 [0] (fun _ => (1 : Int)) = 1 := by decide",
        "l1 [0] (fun _ => (1 : Int)) = 2 := by decide",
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
