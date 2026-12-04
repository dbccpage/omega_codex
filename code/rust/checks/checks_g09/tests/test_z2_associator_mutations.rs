//! Statement mutations of Z2Associator that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module is core-only; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/Z2Associator.lean", "Z2AssociatorMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_associator_xy_not_xyz",
        "def xyz : T3 := fun x y z => x && y && z",
        "def xyz : T3 := fun x y z => x && y",
    ),
    (
        "M2_coboundary_drops_last_term",
        "b y z ^^ b (x ^^ y) z ^^ b x (y ^^ z) ^^ b x y",
        "b y z ^^ b (x ^^ y) z ^^ b x (y ^^ z)",
    ),
    (
        "M3_pentagon_middle_term_wrong",
        "(a x y z ^^ a w (x ^^ y) z ^^ a w x y)",
        "(a x y z ^^ a w (x && y) z ^^ a w x y)",
    ),
    (
        "M4_readout_wrong_entry",
        "def inv (a : T3) : Bool := a true true true ^^ a true false true",
        "def inv (a : T3) : Bool := a true true true ^^ a false false true",
    ),
    (
        "M5_own_neg_made_zero",
        "def ownNeg : T3 := ofVals3 false false false false false false true false",
        "def ownNeg : T3 := ofVals3 false false false false false false false false",
    ),
    (
        "M6_mut_made_xyz",
        "def mutTable : T3 := ofVals3 false false false false false false true true",
        "def mutTable : T3 := ofVals3 false false false false false false false true",
    ),
    (
        "M7_headline_claims_coboundary",
        "theorem xyz_coherent_nontrivial : Coherent xyz ∧ ¬ IsCoboundary xyz :=",
        "theorem xyz_coherent_nontrivial : Coherent xyz ∧ IsCoboundary xyz :=",
    ),
    (
        "M8_xyz_readout_zero",
        "theorem xyz_inv : inv xyz = true := by decide",
        "theorem xyz_inv : inv xyz = false := by decide",
    ),
    (
        "M9_converse_wrong_class",
        "(a : T3) (hc : Coherent a) (hi : inv a = false) :",
        "(a : T3) (hc : Coherent a) (hi : inv a = true) :",
    ),
    (
        "M10_dichotomy_drops_coherence",
        "theorem coherent_class_dichotomy (a : T3) (hc : Coherent a) :",
        "theorem coherent_class_dichotomy (a : T3) :",
    ),
    (
        "M11_invariant_drops_hypothesis",
        "(a : T3) (h : inv a = true) : ¬ IsCoboundary a",
        "(a : T3) : ¬ IsCoboundary a",
    ),
    (
        "M12_zero_table_made_one",
        "def zeroTable : T3 := fun _ _ _ => false",
        "def zeroTable : T3 := fun _ _ _ => true",
    ),
    (
        "M13_exhaustive_search_claims_match",
        "    ¬ ∀ x y z : Bool, xyz x y z = cob (ofVals p q r s) x y z := by",
        "    ∀ x y z : Bool, xyz x y z = cob (ofVals p q r s) x y z := by",
    ),
    (
        "M14_coherent_add_drops_hypothesis",
        "(ha : Coherent a) (hc : Coherent c)",
        "(hc : Coherent c)",
    ),
    (
        "M15_inv_add_and_not_xor",
        "inv (fun x y z => a x y z ^^ c x y z) = (inv a ^^ inv c) := by",
        "inv (fun x y z => a x y z ^^ c x y z) = (inv a && inv c) := by",
    ),
    (
        "M16_xor_five_drops_last_composite_term",
        "((A1 ^^ A2) ^^ (B1 ^^ B2)) = ((C1 ^^ C2) ^^ (D1 ^^ D2) ^^ (E1 ^^ E2)) := by",
        "((A1 ^^ A2) ^^ (B1 ^^ B2)) = ((C1 ^^ C2) ^^ (D1 ^^ D2)) := by",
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
