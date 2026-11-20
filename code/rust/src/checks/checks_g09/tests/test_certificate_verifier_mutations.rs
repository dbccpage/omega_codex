//! Statement mutations of `Computation.CertificateVerifier` (DER-12902) that must fail to compile.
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
        "M01_token_is_refused",
        "if bits = [true] then (true, 1)",
        "if bits = [true] then (false, 1)",
    ),
    (
        "M02_encoded_check_adds_one",
        "verifyCounted (encInput RL s t c) = checkC RL s t c := by",
        "verifyCounted (encInput RL s t c) = (checkC RL s t c).1, (checkC RL s t c).2 + 1 := by",
    ),
    (
        "M03_cubic_constant_four",
        "(verifyCounted bits).2 ≤ 5 * (bits.length + 1) ^ 3 := by",
        "(verifyCounted bits).2 ≤ 4 * (bits.length + 1) ^ 3 := by",
    ),
    (
        "M04_swap3_cost_is_30",
        "(true, 29) := by",
        "(true, 30) := by",
    ),
    (
        "M05_witness_bound_is_the_length",
        "∃ y, y.length ≤ 5 * (x.length + 1) ^ 3 ∧ Accepts (x ++ y)",
        "∃ y, y.length ≤ x.length ∧ Accepts (x ++ y)",
    ),
    (
        "M06_accepted_certificate_does_not_reach",
        "(h : (verifyCounted (encInput RL s t c)).1 = true) : Reach (inRules RL) s t :=",
        "(h : (verifyCounted (encInput RL s t c)).1 = true) : False :=",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "lean4/Computation/CertificateVerifier.lean",
            "CertificateVerifierMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 6);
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
