//! Statement mutations of Curvature.CurvatureCochain that must fail to compile.
//!
//! Each mutation drops a hypothesis, changes a conclusion, a definition or a fixture literal so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports two Omega modules, so the library build must exist under .lake/build.
//!
//! Ported from `tests/test_po_curvature_cochain_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/ProjectionObstruction/Curvature/CurvatureCochain.lean"],
    mutant_file: "CurvatureCochainMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_triple_drops_additivity",
            source: 0,
            old: "(rBA rCB rCA : Int -> Int) (hadd : RespectsSub rBA)\n    (sc sb sa : Int) :",
            new: "(rBA rCB rCA : Int -> Int)\n    (sc sb sa : Int) :",
        },
        Mutation {
            label: "M2_main_drops_tBA_additivity",
            source: 0,
            old: "(hr : RespectsSub T.rBA) (ht : RespectsSub t.tBA) (sd : Int) :\n    T.delta2_delta1 t sd = T.commutatorKT t sd := by\n  have h1",
            new: "(hr : RespectsSub T.rBA) (sd : Int) :\n    T.delta2_delta1 t sd = T.commutatorKT t sd := by\n  have h1",
        },
        Mutation {
            label: "M3_flat_conclusion_one",
            source: 0,
            old: "    T.delta2_delta1 t sd = 0 := by\n  have h := delta2_delta1_eq",
            new: "    T.delta2_delta1 t sd = 1 := by\n  have h := delta2_delta1_eq",
        },
        Mutation {
            label: "M4_legacy_value_changed",
            source: 0,
            old: "legacyT.delta2_delta1 legacyt 1 = 6 /\\ legacyT.commutatorKT legacyt 1 = 6",
            new: "legacyT.delta2_delta1 legacyt 1 = 7 /\\ legacyT.commutatorKT legacyt 1 = 6",
        },
        Mutation {
            label: "M5_legacy_scalar_changed",
            source: 0,
            old: "  rBA := fun x => 2 * x\n",
            new: "  rBA := fun x => 3 * x\n",
        },
        Mutation {
            label: "M6_general_fixture_zero",
            source: 0,
            old: "(legacyT.curvatureCBA 0) = 6",
            new: "(legacyT.curvatureCBA 0) = 0",
        },
        Mutation {
            label: "M7_general_sign_flipped",
            source: 0,
            old: "= T.curvatureCBA (T.rDC sd) - T.curvatureCBA sc := by",
            new: "= T.curvatureCBA (T.rDC sd) + T.curvatureCBA sc := by",
        },
        Mutation {
            label: "M8_tripleD1_sign_changed",
            source: 0,
            old: "def tripleD1 (rBA : Int -> Int) (hCB hCA hBA : Int) : Int := rBA hCB - hCA + hBA",
            new: "def tripleD1 (rBA : Int -> Int) (hCB hCA hBA : Int) : Int := rBA hCB - hCA - hBA",
        },
        Mutation {
            label: "M9_rBA_countermodel_made_additive",
            source: 0,
            old: "  rBA := fun x => x * x\n",
            new: "  rBA := fun x => x\n",
        },
        Mutation {
            label: "M10_tBA_countermodel_made_additive",
            source: 0,
            old: "  tBA := fun x => x + 1\n",
            new: "  tBA := fun x => x\n",
        },
        Mutation {
            label: "M11_flat_drops_dcb_flatness",
            source: 0,
            old: "(hK : T.curvatureCBA (t.tDC sd) = 0) (hD : T.curvatureDCB sd = 0) :",
            new: "(hK : T.curvatureCBA (t.tDC sd) = 0) :",
        },
        Mutation {
            label: "M12_triple_countermodel_value",
            source: 0,
            old: "      = 2\n    /\\ curvature",
            new: "      = 1\n    /\\ curvature",
        },
        Mutation {
            label: "M13_quad_zero_drops_additivity",
            source: 0,
            old: "(T : QuadRestrictionOpCore Int) (hadd : RespectsSub T.rBA)\n    (sd : Int) :",
            new: "(T : QuadRestrictionOpCore Int)\n    (sd : Int) :",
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
