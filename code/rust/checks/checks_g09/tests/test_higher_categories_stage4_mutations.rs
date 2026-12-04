//! Statement mutations across the three Stage 4 Lean modules (`DER-14400`, `DER-14401`,
//! `DER-14402`) that must fail to compile:
//! - `fm/lean/Math/WitnessedDifference/CoherentPresentation2Groupoid.lean`
//! - `fm/lean/Math/WitnessedDifference/RelatedFamily2Groupoid.lean`
//! - `fm/lean/Math/WitnessedDifference/MonoidalAssociatorObstruction.lean`
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes false or ill-typed. All three unmutated modules are compiled
//! first as controls, and all twelve mutants are compiled sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const COHERENT_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/CoherentPresentation2Groupoid.lean",
    "CoherentPresentation2GroupoidMutant.lean",
);

const RELATED_FAMILY_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/RelatedFamily2Groupoid.lean",
    "RelatedFamily2GroupoidMutant.lean",
);

const MONOIDAL_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/MonoidalAssociatorObstruction.lean",
    "MonoidalAssociatorObstructionMutant.lean",
);

const COHERENT_MUTATIONS: &[Mutation] = &[
    (
        "M01_cp2g_eckmann_hilton_hcomp_eq_vcomp_collapses_to_id2",
        "theorem eckmann_hilton_hcomp_eq_vcomp {a : G.Obj} (α β : G.Hom2 (G.id1 a) (G.id1 a)) :\n    G.hloop α β = G.vcomp α β := by",
        "theorem eckmann_hilton_hcomp_eq_vcomp {a : G.Obj} (α β : G.Hom2 (G.id1 a) (G.id1 a)) :\n    G.hloop α β = G.id2 (G.id1 a) := by",
    ),
    (
        "M02_cp2g_int2Groupoid_claims_equal_loops",
        "theorem int2Groupoid_non_subsingleton_loops :\n    (((1 : Int) : int2Groupoid.Hom2 (int2Groupoid.id1 ()) (int2Groupoid.id1 ())) ≠\n      int2Groupoid.id2 (int2Groupoid.id1 ())) ∧",
        "theorem int2Groupoid_non_subsingleton_loops :\n    (((1 : Int) : int2Groupoid.Hom2 (int2Groupoid.id1 ()) (int2Groupoid.id1 ())) =\n      int2Groupoid.id2 (int2Groupoid.id1 ())) ∧",
    ),
    (
        "M03_cp2g_common_unit_interchange_drops_interchange_hyp",
        "    (hh_right : ∀ x : M, h x e = x)\n    (hinterchange : ∀ a1 a2 b1 b2 : M, v (h a1 b1) (h a2 b2) = h (v a1 a2) (v b1 b2))\n    (x y : M) :\n    v x y = v y x := by",
        "    (hh_right : ∀ x : M, h x e = x)\n    (x y : M) :\n    v x y = v y x := by",
    ),
    (
        "M04_cp2g_nonAbelianInterchange_flipped_existential",
        "theorem nonAbelianInterchange_refuted :\n    ¬ ∃ h : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3),",
        "theorem nonAbelianInterchange_refuted :\n    ∃ h : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3),",
    ),
];

const RELATED_FAMILY_MUTATIONS: &[Mutation] = &[
    (
        "M05_rf2g_congruence_walkIso_eq_drops_sound_hyp",
        "theorem congruence_walkIso_eq {D : HFamily} {E : Equations D}\n    (sound : RespectsEquations E) {a b : D.Obj} {u v : Walk D a b}\n    (h : Congruence E u v) : walkIso u = walkIso v := by",
        "theorem congruence_walkIso_eq {D : HFamily} {E : Equations D}\n    {a b : D.Obj} {u v : Walk D a b}\n    (h : Congruence E u v) : walkIso u = walkIso v := by",
    ),
    (
        "M06_rf2g_not_respectsEquations_xorCollapseEq_flipped_positive",
        "theorem not_respectsEquations_xorCollapseEq :\n    ¬ RespectsEquations xorCollapseEq := by",
        "theorem not_respectsEquations_xorCollapseEq :\n    RespectsEquations xorCollapseEq := by",
    ),
    (
        "M07_rf2g_xorCollapseEq_claims_nonempty_wpath2",
        "theorem xorCollapseEq_no_wpath2_and_no_descent :\n    (WPath2 (A := xorPres) (B := xorPres) (walkIso xorNegArrowWalk) (walkIso xorIdArrowWalk) → False) ∧",
        "theorem xorCollapseEq_no_wpath2_and_no_descent :\n    Nonempty (WPath2 (A := xorPres) (B := xorPres) (walkIso xorNegArrowWalk) (walkIso xorIdArrowWalk)) ∧",
    ),
    (
        "M08_rf2g_xorDoubleFlip_relatedClosure_claims_section_exists",
        "theorem xorDoubleFlip_relatedClosure_no_section :\n    ¬ ∃ s : HSec (relatedClosure xorParallelFamily xorDoubleFlipEq respectsEquations_xorDoubleFlipEq),",
        "theorem xorDoubleFlip_relatedClosure_no_section :\n    ∃ s : HSec (relatedClosure xorParallelFamily xorDoubleFlipEq respectsEquations_xorDoubleFlipEq),",
    ),
];

const MONOIDAL_MUTATIONS: &[Mutation] = &[
    (
        "M09_mao_pentagonXor_and_triangleXor_drops_xyz_branch",
        "theorem pentagonXor_and_triangleXor_iff_strict_or_xyz (α : MonoidalAssociator) :\n    (PentagonXor α ∧ TriangleXor α) ↔ (α = strictAssociator ∨ α = xyzAssociator) := by",
        "theorem pentagonXor_and_triangleXor_iff_strict_or_xyz (α : MonoidalAssociator) :\n    (PentagonXor α ∧ TriangleXor α) ↔ α = strictAssociator := by",
    ),
    (
        "M10_mao_xyzAssociator_not_strictifiable_flipped_positive",
        "theorem xyzAssociator_not_strictifiable :\n    ¬ Strictifiable xyzAssociator := by",
        "theorem xyzAssociator_not_strictifiable :\n    Strictifiable xyzAssociator := by",
    ),
    (
        "M11_mao_strictification_must_change_readout_claims_equal_readout",
        "theorem strictification_must_change_readout (β : MonoidalAssociator)\n    (hβ : Strictifiable β) :\n    monoidalParityReadout β = false ∧\n    monoidalParityReadout β ≠ monoidalParityReadout xyzAssociator := by",
        "theorem strictification_must_change_readout (β : MonoidalAssociator)\n    (hβ : Strictifiable β) :\n    monoidalParityReadout β = false ∧\n    monoidalParityReadout β = monoidalParityReadout xyzAssociator := by",
    ),
    (
        "M12_mao_pentagonXor_dichotomy_drops_pentagon_hyp",
        "theorem pentagonXor_dichotomy (α : MonoidalAssociator) (hα : PentagonXor α) :\n    (monoidalParityReadout α = false ∧ Strictifiable α) ∨",
        "theorem pentagonXor_dichotomy (α : MonoidalAssociator) :\n    (monoidalParityReadout α = false ∧ Strictifiable α) ∨",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    COHERENT_HARNESS.assert_table_well_formed(COHERENT_MUTATIONS);
    RELATED_FAMILY_HARNESS.assert_table_well_formed(RELATED_FAMILY_MUTATIONS);
    MONOIDAL_HARNESS.assert_table_well_formed(MONOIDAL_MUTATIONS);
}

#[test]
fn originals_compile_and_mutations_fail_to_compile() {
    if !gate_on("originals_compile_and_mutations_fail_to_compile") {
        return;
    }
    let suites: [(&Harness, &[Mutation]); 3] = [
        (&COHERENT_HARNESS, COHERENT_MUTATIONS),
        (&RELATED_FAMILY_HARNESS, RELATED_FAMILY_MUTATIONS),
        (&MONOIDAL_HARNESS, MONOIDAL_MUTATIONS),
    ];

    let mut faults = Vec::new();
    for (harness, mutations) in suites {
        let original = harness.original();
        let control = harness.compile(&original);
        if !control.ok() {
            faults.push(format!(
                "{} does not compile (code {:?})\n{}",
                harness.source, control.code, control.out
            ));
            continue;
        }
        for (label, old, new) in mutations {
            let count = original.matches(old).count();
            if count != 1 {
                faults.push(format!(
                    "{label}: anchor occurs {count} times in {}",
                    harness.source
                ));
                continue;
            }
            if harness.compile(&original.replacen(old, new, 1)).ok() {
                faults.push(format!("{label} still compiles in {}", harness.source));
            }
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
