//! Statement mutations for `fm/lean/WitnessedDifference/FiniteCorrespondenceGate.lean`
//! (`DER-15009`, Gate 0 / `H_correspondence`) that must fail to compile.
//!
//! Each mutation drops a required hypothesis or flips a theorem conclusion so that the
//! mutated statement becomes false. The unmutated module is compiled first as control,
//! and all six mutants (`M01`..`M06`) are compiled sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const GATE0_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/FiniteCorrespondenceGate.lean",
    "FiniteCorrespondenceGateMutant.lean",
);

const GATE0_MUTATIONS: &[Mutation] = &[
    (
        "M01_fcg_collision_claims_factorsThrough",
        "theorem collision_refutes_factorsThrough {A B V : Type}\n    (T : TranslationMap A B) (readout : A → V)\n    (c : TranslationCollision T readout) :\n    ¬ FactorsThrough T readout := by",
        "theorem collision_refutes_factorsThrough {A B V : Type}\n    (T : TranslationMap A B) (readout : A → V)\n    (c : TranslationCollision T readout) :\n    FactorsThrough T readout := by",
    ),
    (
        "M02_fcg_shared_schema_claims_obstructed_to_gluing",
        "    Nonempty (SystemTranslation reasoningObstructedSys squareGaugeObstructedSys) ∧\n    ¬ Nonempty (SystemTranslation reasoningObstructedSys mpGluingSys) := by",
        "    Nonempty (SystemTranslation reasoningObstructedSys squareGaugeObstructedSys) ∧\n    Nonempty (SystemTranslation reasoningObstructedSys mpGluingSys) := by",
    ),
    (
        "M03_fcg_z5_swap_shadow_claims_factorsThrough",
        "theorem z5_swap_abelian_shadow_collision_refutes_descent\n    (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :\n    ¬ PreservesDistinction (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧\n    ¬ FactorsThrough (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧",
        "theorem z5_swap_abelian_shadow_collision_refutes_descent\n    (S : AbelianIntShadow (Fin 5)) (S2 : AbelianMod2Shadow (Fin 5)) :\n    ¬ PreservesDistinction (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧\n    FactorsThrough (jointAbelianShadowMap S S2) z5LoopZeroProbe ∧",
    ),
    (
        "M04_fcg_fold4_shadow_claims_flat_commutator",
        "    FlatFrameGraph (flatSquareFrame V4) ∧\n    ¬ FlatFrameGraph (squareCommutatorFrame fold01Bij fold02Bij) := by",
        "    FlatFrameGraph (flatSquareFrame V4) ∧\n    FlatFrameGraph (squareCommutatorFrame fold01Bij fold02Bij) := by",
    ),
    (
        "M05_fcg_linear_subdivision_drops_m_nonzero_hyp",
        "theorem linear_area_subdivision_invariant (A m : Q) (hm : m ≠ 0) :\n    linearAreaSubdivisionSum A m = A :=",
        "theorem linear_area_subdivision_invariant (A m : Q) :\n    linearAreaSubdivisionSum A m = A :=",
    ),
    (
        "M06_fcg_regge_to_cut_hex_claims_deficit_factors",
        "    ¬ PreservesDistinction reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn ∧\n    ¬ FactorsThrough reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn :=",
        "    ¬ PreservesDistinction reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn ∧\n    FactorsThrough reggeToCutTranslation ReggeSqLinkPres.declaredDeficitFullTurn :=",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    GATE0_HARNESS.assert_table_well_formed(GATE0_MUTATIONS);
}

#[test]
fn original_compiles_and_mutations_fail_to_compile() {
    if !gate_on("original_compiles_and_mutations_fail_to_compile") {
        return;
    }
    let original = GATE0_HARNESS.original();
    let control = GATE0_HARNESS.compile(&original);
    assert!(
        control.ok(),
        "{} does not compile (code {:?})\n{}",
        GATE0_HARNESS.source,
        control.code,
        control.out
    );

    let mut faults = Vec::new();
    for (label, old, new) in GATE0_MUTATIONS {
        let count = original.matches(old).count();
        if count != 1 {
            faults.push(format!(
                "{label}: anchor occurs {count} times in {}",
                GATE0_HARNESS.source
            ));
            continue;
        }
        if GATE0_HARNESS.compile(&original.replacen(old, new, 1)).ok() {
            faults.push(format!("{label} still compiles in {}", GATE0_HARNESS.source));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
