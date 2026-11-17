//! Statement mutations of `WitnessedDifference.TallyLadder` (DER-11100) that must fail to
//! compile.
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
        "M01_two_run_cap_at_the_quantum_value",
        "      ↔ p*p + 4*(p*d) ≤ 3*(d*d) := by",
        "      ↔ 2*(p*p) ≤ d*d := by",
    ),
    (
        "M02_two_run_cap_atoms_loosened",
        "    Y + 4 * Z ≤ 3 * X := by",
        "    Y + 3 * Z ≤ 3 * X := by",
    ),
    (
        "M03_three_run_cap_loosened",
        "    p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by",
        "    p*p*p + 2*(d*d*p) ≤ 2*(d*d*d) := by",
    ),
    (
        "M04_two_run_certificate_without_the_zero_count",
        "  (if a = 0 ∧ b = 0 then 0 else 2) - k.2.2 * a * b",
        "  (if a = 0 ∧ b = 0 then 0 else 1) - k.2.2 * a * b",
    ),
    (
        "M05_majority_certificate_overweighted",
        "def K3 (k : Nat × Nat × Int) (a b : Int) : Int := 1 - 2 * k.2.2 * sgn a * sgn b",
        "def K3 (k : Nat × Nat × Int) (a b : Int) : Int := 1 - 3 * k.2.2 * sgn a * sgn b",
    ),
    (
        "M06_family_a_wrong_pair_weight",
        "  else if z ∈ orbPair then (8, -24, 0)",
        "  else if z ∈ orbPair then (8, -16, 0)",
    ),
    (
        "M07_two_run_table_wrong_zero_cell",
        "  if a = 0 ∧ b = 0 then (64, 64, 0)\n  else if a = 0 ∨ b = 0 then (32, -32, 0)",
        "  if a = 0 ∧ b = 0 then (64, 32, 0)\n  else if a = 0 ∨ b = 0 then (32, -32, 0)",
    ),
    (
        "M08_three_fifths_glues_at_three_runs",
        "theorem fixture_three_fifths_refused_at_three : ¬ ((3:Int)*3*3 + 3*(5*5*3) ≤ 2*(5*5*5)) := by",
        "theorem fixture_three_fifths_refused_at_three : ((3:Int)*3*3 + 3*(5*5*3) ≤ 2*(5*5*5)) := by",
    ),
    (
        "M09_three_run_iff_loosened",
        "      ↔ p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by",
        "      ↔ p*p*p + 2*(d*d*p) ≤ 2*(d*d*d) := by",
    ),
    (
        "M10_low_family_wrong_weight",
        "(famLowO9, (11, -16, 10, -20))",
        "(famLowO9, (11, -16, 10, -21))",
    ),
    (
        "M11_high_family_wrong_weight",
        "(famHighO8, (16, 60, -72, 40))",
        "(famHighO8, (16, 60, -72, 41))",
    ),
    (
        "M12_all_runs_cap_at_one_over_root_three",
        "    2 * (p * p) < d * d := by",
        "    3 * (p * p) < d * d := by",
    ),
    (
        "M13_square_root_of_one_is_irrational",
        "d.natAbs ≤ m → d * d = p * p + p * p → d = 0",
        "d.natAbs ≤ m → d * d = p * p → d = 0",
    ),
    (
        "M14_square_form_reads_a1_in_the_wrong_context",
        "def kx (d : Int) (k : Nat × Nat × Int) : Int := if k.2.1 = 2 then d * d else 0",
        "def kx (d : Int) (k : Nat × Nat × Int) : Int := if k.2.1 = 3 then d * d else 0",
    ),
    (
        "M15_cross_moment_ignores_the_sign",
        "theorem pp_ra (n : Nat) (d p s : Int) : d * PP n d p s = s * (p * RA n d p s) := by",
        "theorem pp_ra (n : Nat) (d p s : Int) : d * PP n d p s = p * RA n d p s := by",
    ),
    (
        "M16_n_run_table_off_by_scale",
        "    tabN 3 d p k A B = tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k A B := by",
        "    tabN 3 d p k A B = 8 * tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k A B := by",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/WitnessedDifference/TallyLadder.lean", "TallyLadderMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 16);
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
