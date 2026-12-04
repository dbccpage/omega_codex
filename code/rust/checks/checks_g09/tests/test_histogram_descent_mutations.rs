//! Statement mutations of `OmegaCodex.HistogramDescent` (DER-12201) that must fail to compile.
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
        "M01_nf_subtracts_the_first_count",
        "def nf (p : Nat) (c : Nat → Int) (j : Nat) : Int := c j - c (p - 1)",
        "def nf (p : Nat) (c : Nat → Int) (j : Nat) : Int := c j - c 0 + c (p - 1)",
    ),
    (
        "M02_phi_five_at_three_is_not_eleven_squared",
        "theorem phi_five_at_three : phi 5 3 = 11 * 11 := by decide",
        "theorem phi_five_at_three : phi 5 3 = 11 * 12 := by decide",
    ),
    (
        "M03_bump_is_flat",
        "    ¬ Flat 5 bump ∧ Flat 5 zero := by",
        "    Flat 5 bump ∧ Flat 5 zero := by",
    ),
    (
        "M04_f11_reports_differ",
        "    ev 5 3 bump % 11 = ev 5 3 zero % 11 ∧",
        "    ev 5 3 bump % 11 ≠ ev 5 3 zero % 11 ∧",
    ),
    (
        "M05_factor_without_the_root_relation",
        "theorem ev_factors_through_nf (p : Nat) (z l : Int) (c : Nat → Int) (hroot : l ∣ phi p z) :",
        "theorem ev_factors_through_nf (p : Nat) (z l : Int) (c : Nat → Int) (hroot : True) :",
    ),
    (
        "M06_ev_sub_const_wrong_sign",
        "    ev p z (fun j => c j - k) = ev p z c - k * phi p z := by",
        "    ev p z (fun j => c j - k) = ev p z c + k * phi p z := by",
    ),
    (
        "M07_flat_descends_on_the_empty_carrier_only",
        "theorem flat_descends_nf (p : Nat) (hp : 0 < p) (c c' : Nat → Int)",
        "theorem flat_descends_nf (p : Nat) (hp : 0 ≤ p) (c c' : Nat → Int)",
    ),
    (
        "M08_root_relation_at_the_wrong_prime",
        "    (11 : Int) ∣ phi 5 3 ∧",
        "    (13 : Int) ∣ phi 5 3 ∧",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/OmegaCodex/HistogramDescent.lean", "HistogramDescentMutant.lean") }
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
