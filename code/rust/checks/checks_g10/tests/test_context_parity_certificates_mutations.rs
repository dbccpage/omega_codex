//! Statement mutations of ContextParityCertificates that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! Ported from `tests/test_context_parity_certificates_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/WitnessedDifference/ContextParityCertificates.lean"],
    mutant_file: "ContextParityCertificatesMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_soundness_drops_odd_count",
            source: 0,
            old: "theorem parity_certificate_sound (cs : List (List Nat)) (he : AllEven cs)\n    (ho : cs.length % 2 = 1) :\n",
            new: "theorem parity_certificate_sound (cs : List (List Nat)) (he : AllEven cs) :\n",
        },
        Mutation {
            label: "M2_soundness_drops_even_degrees",
            source: 0,
            old: "theorem parity_certificate_sound (cs : List (List Nat)) (he : AllEven cs)\n    (ho : cs.length % 2 = 1) :\n",
            new: "theorem parity_certificate_sound (cs : List (List Nat))\n    (ho : cs.length % 2 = 1) :\n",
        },
        Mutation {
            label: "M3_total_even_becomes_odd",
            source: 0,
            old: "    total v cs % 2 = 0 := by\n  rw [sum_flatten]",
            new: "    total v cs % 2 = 1 := by\n  rw [sum_flatten]",
        },
        Mutation {
            label: "M4_odd_size_drops_odd_d",
            source: 0,
            old: "theorem no_odd_size_certificate (cs : List (List Nat)) (d : Nat) (hd : d % 2 = 1)\n    (hu : ∀ c ∈ cs, c.length = d) :\n",
            new: "theorem no_odd_size_certificate (cs : List (List Nat)) (d : Nat)\n    (hu : ∀ c ∈ cs, c.length = d) :\n",
        },
        Mutation {
            label: "M5_double_count_drops_nodup",
            source: 0,
            old: "    (hR : R.Nodup) (hcov : ∀ x ∈ cs.flatten, x ∈ R) :\n",
            new: "    (hcov : ∀ x ∈ cs.flatten, x ∈ R) :\n",
        },
        Mutation {
            label: "M6_cycle_fixture_valuation",
            source: 0,
            old: "def altVal (n : Nat) : Nat := if n % 2 = 0 then 1 else 0",
            new: "def altVal (n : Nat) : Nat := if n % 3 = 0 then 1 else 0",
        },
        Mutation {
            label: "M7_mermin_peres_third_column_even",
            source: 0,
            old: "(s1 ^^ s4 ^^ s7) = false ∧ (s2 ^^ s5 ^^ s8) = true) := by\n  decide",
            new: "(s1 ^^ s4 ^^ s7) = false ∧ (s2 ^^ s5 ^^ s8) = false) := by\n  decide",
        },
        Mutation {
            label: "M8_ghz_first_product_flipped",
            source: 0,
            old: "      ¬ (sgn x1 * sgn x2 * sgn x3 = 1 ∧",
            new: "      ¬ (sgn x1 * sgn x2 * sgn x3 = -1 ∧",
        },
        Mutation {
            label: "M9_sign_convention_collapsed",
            source: 0,
            old: "def sgn (b : Bool) : Int := if b then -1 else 1",
            new: "def sgn (b : Bool) : Int := if b then 1 else 1",
        },
        Mutation {
            label: "M10_specker_drops_third_pair",
            source: 0,
            old: "    (hbc : MargBC d000 d001 d010 d011 d100 d101 d110 d111)\n    (hca : MargCA d000 d001 d010 d011 d100 d101 d110 d111) : False := by\n  unfold MargAB at hab\n  unfold MargBC at hbc\n  unfold MargCA at hca\n",
            new: "    (hbc : MargBC d000 d001 d010 d011 d100 d101 d110 d111) : False := by\n  unfold MargAB at hab\n  unfold MargBC at hbc\n",
        },
        Mutation {
            label: "M11_specker_drops_nonnegativity",
            source: 0,
            old: "    (n0 : 0 ≤ d000) (n7 : 0 ≤ d111)\n",
            new: "    (n0 : 0 ≤ d000)\n",
        },
        Mutation {
            label: "M12_specker_fixture_mass_changed",
            source: 0,
            old: "abbrev MargAB (d000 d001 d010 d011 d100 d101 d110 d111 : Int) : Prop :=\n  d000 + d001 = 0 ∧ d010 + d011 = 1 ∧ d100 + d101 = 1 ∧ d110 + d111 = 0",
            new: "abbrev MargAB (d000 d001 d010 d011 d100 d101 d110 d111 : Int) : Prop :=\n  d000 + d001 = 0 ∧ d010 + d011 = 2 ∧ d100 + d101 = 1 ∧ d110 + d111 = 0",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
