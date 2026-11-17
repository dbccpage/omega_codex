//! Statement mutations of `WitnessedDifference.HarmonicResidualL1` (DER-11020) that must fail
//! to compile.
//!
//! Each row makes a definition, a bound or a fixture false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_triangle_least_cost_is_four_c",
        "    3 * c.natAbs ≤ triCost (triResidual (3 * c) a b d) := by",
        "    4 * c.natAbs ≤ triCost (triResidual (3 * c) a b d) := by",
    ),
    (
        "M02_two_triangle_least_cost_is_five_c",
        "    4 * c.natAbs ≤ twoCost (twoResidual (4 * c) u0 u1 u2 u3) := by",
        "    5 * c.natAbs ≤ twoCost (twoResidual (4 * c) u0 u1 u2 u3) := by",
    ),
    (
        "M03_balanced_residual_costs_four_c",
        "theorem two_harmonic_cost (c : Int) : twoCost (2 * c, c, c, c, c) = 6 * c.natAbs := by",
        "theorem two_harmonic_cost (c : Int) : twoCost (2 * c, c, c, c, c) = 4 * c.natAbs := by",
    ),
    (
        "M04_strict_gap_without_a_nonzero_claim",
        "theorem two_harmonic_not_l1_minimal (c : Int) (hc : c ≠ 0) :",
        "theorem two_harmonic_not_l1_minimal (c : Int) (hc : c = c) :",
    ),
    (
        "M05_balanced_residual_is_flat",
        "    twoResidual (4 * c) u0 u1 u2 u3 = (2 * c, c, c, c, c) := by",
        "    twoResidual (4 * c) u0 u1 u2 u3 = (c, c, c, c, c) := by",
    ),
    (
        "M06_triangle_uniqueness_without_balance",
        "  r.2.2 = r.1 ∧ r.1 = r.2.1 ∧ r.2.1 = r.2.2",
        "  r.2.2 = r.2.2 ∧ r.1 = r.1 ∧ r.2.1 = r.2.1",
    ),
    (
        "M07_claim_not_on_the_shared_edge",
        "  (w - (u1 - u0), 0 - (u2 - u1), 0 - (u0 - u2), 0 - (u3 - u1), 0 - (u0 - u3))",
        "  (0 - (u1 - u0), w - (u2 - u1), 0 - (u0 - u2), 0 - (u3 - u1), 0 - (u0 - u3))",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("lean4/WitnessedDifference/HarmonicResidualL1.lean", "HarmonicResidualL1Mutant.lean")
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
