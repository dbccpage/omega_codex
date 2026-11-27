//! Statement mutations of DualWitness.GeneralCertificate that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports Omega modules, so `LEAN_PATH` must point at `.lake/build/lib/lean`
//! with the DualWitness modules built.
//!
//! Ported from `tests/test_po_dual_witness_general_certificate_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/ProjectionObstruction/DualWitness/GeneralCertificate.lean"],
    mutant_file: "GeneralCertificateMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_box_hypothesis_weakened",
            source: 0,
            old: "theorem mul_le_weight_mul_natAbs (y r : Int) (w : Nat) (h : Int.natAbs y <= w) :\n",
            new: "theorem mul_le_weight_mul_natAbs (y r : Int) (w : Nat) (h : Int.natAbs y <= w + 1) :\n",
        },
        Mutation {
            label: "M2_dotProduct_bound_drops_box",
            source: 0,
            old: "    (h_box : forall i, Int.natAbs (Y i) <= w i) :\n    dotProduct Y r <= weightedL1 w r :=\n",
            new: "    :\n    dotProduct Y r <= weightedL1 w r :=\n",
        },
        Mutation {
            label: "M3_weak_duality_drops_cocycle",
            source: 0,
            old: "    (h_cocycle : forall gamma, dotProduct Y (sys.applyM gamma) = 0)\n    (gamma : Fin k -> Int) :\n    sys.dualObjective Y <= sys.primalObjective gamma := by\n",
            new: "    (gamma : Fin k -> Int) :\n    sys.dualObjective Y <= sys.primalObjective gamma := by\n",
        },
        Mutation {
            label: "M4_weak_duality_strengthened",
            source: 0,
            old: "    sys.dualObjective Y <= sys.primalObjective gamma := by\n  have h1",
            new: "    sys.dualObjective Y + 1 <= sys.primalObjective gamma := by\n  have h1",
        },
        Mutation {
            label: "M5_residual_sign_flipped",
            source: 0,
            old: "dotProduct Y (sys.residual gamma) = sys.dualObjective Y - dotProduct Y (sys.applyM gamma) := by",
            new: "dotProduct Y (sys.residual gamma) = sys.dualObjective Y + dotProduct Y (sys.applyM gamma) := by",
        },
        Mutation {
            label: "M6_optimality_drops_zero_gap",
            source: 0,
            old: "    (h_gap : sys.primalObjective gammaStar = sys.dualObjective witnessY)\n    (gamma : Fin k -> Int) :\n",
            new: "    (gamma : Fin k -> Int) :\n",
        },
        Mutation {
            label: "M7_zero_weight_lemma_drops_weight_hypothesis",
            source: 0,
            old: "    (h_box : Int.natAbs (Y i) <= w i) (h_w : w i = 0) : Y i = 0 := by",
            new: "    (h_box : Int.natAbs (Y i) <= w i) : Y i = 0 := by",
        },
        Mutation {
            label: "M8_zero_weight_fixture_weight_changed",
            source: 0,
            old: "def zeroWeights : Fin 3 -> Nat := fun i => if i.val = 0 then 0 else 1",
            new: "def zeroWeights : Fin 3 -> Nat := fun i => if i.val = 0 then 1 else 1",
        },
        Mutation {
            label: "M9_cocycle_fixture_witness_made_cocycle",
            source: 0,
            old: "def cocycleFixtureY : Fin 3 -> Int := fun i => if i.val = 0 then 1 else 0",
            new: "def cocycleFixtureY : Fin 3 -> Int := fun i => if i.val = 0 then 1 else 1",
        },
        Mutation {
            label: "M10_cocycle_fixture_gauge_zeroed",
            source: 0,
            old: "def cocycleFixtureGamma : Fin 3 -> Int := fun i => if i.val = 1 then 1 else 0",
            new: "def cocycleFixtureGamma : Fin 3 -> Int := fun i => if i.val = 1 then 0 else 0",
        },
        Mutation {
            label: "M11_finSum_add_extra_term",
            source: 0,
            old: "    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by",
            new: "    finSum n (fun i => f i + g i) = finSum n f + finSum n g + 1 := by",
        },
        Mutation {
            label: "M12_finSum_mono_reversed",
            source: 0,
            old: "    finSum n f <= finSum n g := by\n  induction n with\n  | zero => exact Int.le_refl 0",
            new: "    finSum n g <= finSum n f := by\n  induction n with\n  | zero => exact Int.le_refl 0",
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
