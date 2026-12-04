//! Statement mutations across Wave-1 and Wave-2 Lean modules (`NumberTheory.FermatPrimes`,
//! `WitnessedDifference.IncrementalF2Repair`, and `OmegaCodex.WitnessedPackageComposition`).
//!
//! `wave1_wave2_mutation_anchors` needs no Lean toolchain and always runs; the compiling
//! checks run when `OMEGA_TEST_LEAN_MUTATIONS=1` and prebuild all three Lean target modules once
//! via a shared `std::sync::Once` helper (`Harness::prebuild` is set to `None` on each harness).

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};
use codex_check_common::repo_root;
use std::process::{Command, Stdio};
use std::sync::Once;

static WAVE_PREBUILD: Once = Once::new();

fn ensure_wave_prebuild() {
    WAVE_PREBUILD.call_once(|| {
        let targets = [
            "NumberTheory.FermatPrimes",
            "WitnessedDifference.IncrementalF2Repair",
            "OmegaCodex.WitnessedPackageComposition",
        ];
        let status = Command::new("lake")
            .arg("build")
            .args(targets)
            .current_dir(repo_root())
            .stdout(Stdio::null())
            .status()
            .unwrap_or_else(|e| panic!("cannot run lake: {e}"));
        assert!(status.success(), "lake build {targets:?} failed");
    });
}

const FERMAT_HARNESS: Harness = Harness::new(
    "lean4/NumberTheory/FermatPrimes.lean",
    "Wave2FermatPrimesMutant.lean",
);

const REPAIR_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/IncrementalF2Repair.lean",
    "Wave2IncrementalF2RepairMutant.lean",
);

const PACKAGE_HARNESS: Harness = Harness::new(
    "fm/lean/OmegaCodex/WitnessedPackageComposition.lean",
    "Wave2WitnessedPackageCompositionMutant.lean",
);

const FERMAT_MUTATIONS: &[Mutation] = &[
    (
        "F1_pepin_iff_drop_n_ge_1",
        "theorem pepin_iff {n : Nat} (hn : 1 ≤ n) :\n    isPrime (fermatNum n) ↔ 3 ^ ((fermatNum n - 1) / 2) % fermatNum n = fermatNum n - 1 :=\n",
        "theorem pepin_iff {n : Nat} :\n    isPrime (fermatNum n) ↔ 3 ^ ((fermatNum n - 1) / 2) % fermatNum n = fermatNum n - 1 :=\n",
    ),
    (
        "F2_pepin_fermat_1_wrong_remainder",
        "theorem pepin_fermat_1 :\n    3 ^ ((fermatNum 1 - 1) / 2) % fermatNum 1 = fermatNum 1 - 1 :=\n",
        "theorem pepin_fermat_1 :\n    3 ^ ((fermatNum 1 - 1) / 2) % fermatNum 1 = fermatNum 1 - 2 :=\n",
    ),
    (
        "F3_pepin_necessary_remainder_one",
        "theorem pepin_necessary {n : Nat} (hn : 1 ≤ n) (hp : isPrime (fermatNum n)) :\n    3 ^ ((fermatNum n - 1) / 2) % fermatNum n = fermatNum n - 1 := by\n",
        "theorem pepin_necessary {n : Nat} (hn : 1 ≤ n) (hp : isPrime (fermatNum n)) :\n    3 ^ ((fermatNum n - 1) / 2) % fermatNum n = 1 := by\n",
    ),
];

const REPAIR_MUTATIONS: &[Mutation] = &[
    (
        "I1_coupled_wrong_adjoint_indices",
        "theorem coupled_colAdd_rowAdd_mul {nC nE nV : Nat}\n    (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) (dst src : Fin nE) (hne : dst ≠ src) :\n    matMul (colAdd D1 src dst) (rowAdd D0 dst src) = matMul D1 D0 := by\n",
        "theorem coupled_colAdd_rowAdd_mul {nC nE nV : Nat}\n    (D1 : F2Mat nC nE) (D0 : F2Mat nE nV) (dst src : Fin nE) (hne : dst ≠ src) :\n    matMul (colAdd D1 dst src) (rowAdd D0 dst src) = matMul D1 D0 := by\n",
    ),
    (
        "I2_uncoupled_diamond_claims_chainLaw",
        "theorem uncoupled_diamond_breaks_chainLaw :\n    ¬ ChainLaw diamondD1 (rowAdd diamondD0 0 3) := by decide\n",
        "theorem uncoupled_diamond_breaks_chainLaw :\n    ChainLaw diamondD1 (rowAdd diamondD0 0 3) := by decide\n",
    ),
    (
        "I3_coupled_cocycle_wrong_bit_order",
        "theorem coupled_cocycle_transport {nC nE : Nat}\n    (D1 : F2Mat nC nE) (z : F2Vec nE) (dst src : Fin nE) (hne : dst ≠ src) :\n    matVec (colAdd D1 src dst) (vecAddBit z dst src) = matVec D1 z := by\n",
        "theorem coupled_cocycle_transport {nC nE : Nat}\n    (D1 : F2Mat nC nE) (z : F2Vec nE) (dst src : Fin nE) (hne : dst ≠ src) :\n    matVec (colAdd D1 src dst) (vecAddBit z src dst) = matVec D1 z := by\n",
    ),
    (
        "I4_coupled_trace_drops_hval",
        "theorem runCoupledTrace_preserves_valid {nC nE nV : Nat}\n    (trace : List (CoupledEdit nC nE nV)) :\n    ∀ st : CoupledState nC nE nV, ValidCoupledState st →\n      ValidCoupledState (runCoupledTrace st trace) := by\n",
        "theorem runCoupledTrace_preserves_valid {nC nE nV : Nat}\n    (trace : List (CoupledEdit nC nE nV)) :\n    ∀ st : CoupledState nC nE nV,\n      ValidCoupledState (runCoupledTrace st trace) := by\n",
    ),
    (
        "I5_diamond_shears_claims_commuting",
        "      (runCoupledTrace diamondInitState [s1, s2]).D0 ≠\n        (runCoupledTrace diamondInitState [s2, s1]).D0 := by\n",
        "      (runCoupledTrace diamondInitState [s1, s2]).D0 =\n        (runCoupledTrace diamondInitState [s2, s1]).D0 := by\n",
    ),
];

const PACKAGE_MUTATIONS: &[Mutation] = &[
    (
        "W1_pentachoron_strict_optimal_false",
        "theorem pentachoron_certificate_optimal (gamma : Fin 5 → Int) :\n    pentachoronSystem.primalObjective pentachoronCertificate.gammaStar ≤\n      pentachoronSystem.primalObjective gamma :=\n",
        "theorem pentachoron_certificate_optimal (gamma : Fin 5 → Int) :\n    pentachoronSystem.primalObjective pentachoronCertificate.gammaStar <\n      pentachoronSystem.primalObjective gamma :=\n",
    ),
    (
        "W2_pentachoron_zero_gauge_reversed",
        "theorem pentachoron_zero_gauge_suboptimal :\n    pentachoronShiftedSystem.primalObjective pentachoronGaugeStar <\n      pentachoronShiftedSystem.primalObjective (fun _ => 0) := by\n",
        "theorem pentachoron_zero_gauge_suboptimal :\n    pentachoronShiftedSystem.primalObjective pentachoronGaugeStar >\n      pentachoronShiftedSystem.primalObjective (fun _ => 0) := by\n",
    ),
    (
        "W3_count_5_6_below_threshold",
        "theorem count_5_4_and_5_6 :\n    circuitCount 5 4 = 25401600 ∧ ¬ circuitCount 5 6 < 2 ^ 2 ^ 5 :=\n",
        "theorem count_5_4_and_5_6 :\n    circuitCount 5 4 = 25401600 ∧ circuitCount 5 6 < 2 ^ 2 ^ 5 :=\n",
    ),
    (
        "W4_five_input_bound_pushed_to_6",
        "theorem five_input_fn_needs_six :\n    ∃ f : (Fin 5 → Bool) → Bool, ∀ s' c, s' ≤ 5 → WF 5 s' c →\n      ∃ x : Fin 5 → Bool, eval c x ≠ f x := by\n",
        "theorem five_input_fn_needs_six :\n    ∃ f : (Fin 5 → Bool) → Bool, ∀ s' c, s' ≤ 6 → WF 5 s' c →\n      ∃ x : Fin 5 → Bool, eval c x ≠ f x := by\n",
    ),
    (
        "W5_within_class_drops_hsim",
        "theorem withinClassUpdate_behavioralEq_iff {State Context Readout : Type _}\n    [DecidableEq State] [DecidableEq Context]\n    (action : Context → State → State) (observe : State → Readout)\n    (u : State) (ctx0 : Context) (tgt : State)\n    (hsim : BehavioralEq action observe (action ctx0 u) tgt)\n    (x y : State) :\n",
        "theorem withinClassUpdate_behavioralEq_iff {State Context Readout : Type _}\n    [DecidableEq State] [DecidableEq Context]\n    (action : Context → State → State) (observe : State → Readout)\n    (u : State) (ctx0 : Context) (tgt : State)\n    (x y : State) :\n",
    ),
    (
        "W6_outside_cone_drops_hy",
        "theorem outsideCone_behavioralEq_iff {State Context Readout : Type _}\n    [DecidableEq State] [DecidableEq Context]\n    (action : Context → State → State) (observe : State → Readout)\n    (u : State) (ctx0 : Context) (tgt : State)\n    (x y : State)\n    (hx : ¬ ReachesState action x u) (hy : ¬ ReachesState action y u) :\n",
        "theorem outsideCone_behavioralEq_iff {State Context Readout : Type _}\n    [DecidableEq State] [DecidableEq Context]\n    (action : Context → State → State) (observe : State → Readout)\n    (u : State) (ctx0 : Context) (tgt : State)\n    (x y : State)\n    (hx : ¬ ReachesState action x u) :\n",
    ),
    (
        "W7_clocked_size_law_drops_steps",
        "theorem runClocked_size_law (M : Machine TmCell Nat) (q0 : Nat) (k : Nat) (x : List Bool) :\n    (decodeCfg (runClocked M k (initCfg q0 x)).1).length ≤\n      (runClocked M k (initCfg q0 x)).2 + x.length := by\n",
        "theorem runClocked_size_law (M : Machine TmCell Nat) (q0 : Nat) (k : Nat) (x : List Bool) :\n    (decodeCfg (runClocked M k (initCfg q0 x)).1).length ≤\n      x.length := by\n",
    ),
    (
        "W8_tm0_const_budget_negation_dropped",
        "theorem tm0_no_const_budget_decides_allTrue :\n    ¬ ∃ (p : cleanTm0CostModel.Prog) (C : Nat),\n      Decides cleanTm0CostModel p allTrue ∧\n        ∀ x : List Bool, cleanTm0CostModel.steps p x ≤ C := by\n",
        "theorem tm0_no_const_budget_decides_allTrue :\n    ∃ (p : cleanTm0CostModel.Prog) (C : Nat),\n      Decides cleanTm0CostModel p allTrue ∧\n        ∀ x : List Bool, cleanTm0CostModel.steps p x ≤ C := by\n",
    ),
    (
        "W9_clean_tm0_claims_decides_allTrue",
        "theorem cleanTM0_cannot_decide_allTrue :\n    ¬ ∃ p : CleanTM0, Decides cleanTm0CostModel p allTrue := by\n",
        "theorem cleanTM0_cannot_decide_allTrue :\n    ∃ p : CleanTM0, Decides cleanTm0CostModel p allTrue := by\n",
    ),
    (
        "W10_blank_clean_const_budget_negation_dropped",
        "theorem blankCleanTm0_no_const_budget_decides_allTrue :\n    ¬ ∃ (p : blankCleanTm0CostModel.Prog) (C : Nat),\n      Decides blankCleanTm0CostModel p allTrue ∧\n        ∀ x : List Bool, blankCleanTm0CostModel.steps p x ≤ C := by\n",
        "theorem blankCleanTm0_no_const_budget_decides_allTrue :\n    ∃ (p : blankCleanTm0CostModel.Prog) (C : Nat),\n      Decides blankCleanTm0CostModel p allTrue ∧\n        ∀ x : List Bool, blankCleanTm0CostModel.steps p x ≤ C := by\n",
    ),
    (
        "W11_allTrue_blank_steps_wrong_coeff",
        "theorem allTrueBlankCleanTM0_steps (b : Bool) (bs : List Bool) :\n    blankCleanTm0CostModel.steps allTrueBlankCleanTM0 (b :: bs) = 4 * (b :: bs).length := by\n",
        "theorem allTrueBlankCleanTM0_steps (b : Bool) (bs : List Bool) :\n    blankCleanTm0CostModel.steps allTrueBlankCleanTM0 (b :: bs) = 3 * (b :: bs).length := by\n",
    ),
    (
        "W12_step_only_simulation_negation_dropped",
        "theorem no_stepOnlySimulation_fnModel_to_blankCleanTm0 :\n    ¬ Nonempty (StepOnlySimulation fnModel blankCleanTm0CostModel) := by\n",
        "theorem no_stepOnlySimulation_fnModel_to_blankCleanTm0 :\n    Nonempty (StepOnlySimulation fnModel blankCleanTm0CostModel) := by\n",
    ),
    (
        "W13_batched_within_class_drops_hsim",
        "theorem batchedWithinClass_behavioralEq_iff {State Context Readout : Type _}\n    (action action' : Context → State → State) (observe : State → Readout)\n    (hsim : ∀ (c : Context) (s : State),\n      BehavioralEq action observe (action' c s) (action c s))\n    (x y : State) :\n",
        "theorem batchedWithinClass_behavioralEq_iff {State Context Readout : Type _}\n    (action action' : Context → State → State) (observe : State → Readout)\n    (x y : State) :\n",
    ),
    (
        "W14_batched_outside_cone_drops_hy",
        "theorem batchedOutsideCone_behavioralEq_iff {State Context Readout : Type _}\n    (action action' : Context → State → State) (observe : State → Readout)\n    (Edited : State → Prop)\n    (hagree : ∀ (c : Context) (s : State), ¬ Edited s → action' c s = action c s)\n    (x y : State)\n    (hx : ¬ ReachesEdited action Edited x) (hy : ¬ ReachesEdited action Edited y) :\n",
        "theorem batchedOutsideCone_behavioralEq_iff {State Context Readout : Type _}\n    (action action' : Context → State → State) (observe : State → Readout)\n    (Edited : State → Prop)\n    (hagree : ∀ (c : Context) (s : State), ¬ Edited s → action' c s = action c s)\n    (x y : State)\n    (hx : ¬ ReachesEdited action Edited x) :\n",
    ),
    (
        "W15_multi_clocked_steps_strict_lt_false",
        "theorem runMultiClocked_steps_le {k : Nat} (M : MultiMachine k) :\n    ∀ (fuel : Nat) (c : MultiCfg k), (runMultiClocked M fuel c).2 ≤ fuel\n",
        "theorem runMultiClocked_steps_le {k : Nat} (M : MultiMachine k) :\n    ∀ (fuel : Nat) (c : MultiCfg k), (runMultiClocked M fuel c).2 < fuel\n",
    ),
    (
        "W16_multi_clocked_size_law_drops_steps",
        "theorem runMultiClocked_size_law {k : Nat} (M : MultiMachine k) (q0 fuel : Nat) (x : List Bool) :\n    (decodeCfg (runMultiClocked M fuel (initMultiCfg k q0 x)).1.io).length ≤\n      (runMultiClocked M fuel (initMultiCfg k q0 x)).2 + x.length := by\n",
        "theorem runMultiClocked_size_law {k : Nat} (M : MultiMachine k) (q0 fuel : Nat) (x : List Bool) :\n    (decodeCfg (runMultiClocked M fuel (initMultiCfg k q0 x)).1.io).length ≤\n      x.length := by\n",
    ),
    (
        "W17_multi_tape_const_budget_negation_dropped",
        "theorem multiTape_no_const_budget_decides_allTrue :\n    ¬ ∃ (p : multiTapeTm0CostModel.Prog) (C : Nat),\n      Decides multiTapeTm0CostModel p allTrue ∧\n        ∀ x : List Bool, multiTapeTm0CostModel.steps p x ≤ C := by\n",
        "theorem multiTape_no_const_budget_decides_allTrue :\n    ∃ (p : multiTapeTm0CostModel.Prog) (C : Nat),\n      Decides multiTapeTm0CostModel p allTrue ∧\n        ∀ x : List Bool, multiTapeTm0CostModel.steps p x ≤ C := by\n",
    ),
    (
        "W18_fst_multi_tape_steps_wrong_coeff",
        "theorem fstMultiTapeTM0_steps_le (w : List Bool) :\n    multiTapeTm0CostModel.steps fstMultiTapeTM0 w ≤ 3 * w.length + 2 := by\n",
        "theorem fstMultiTapeTM0_steps_le (w : List Bool) :\n    multiTapeTm0CostModel.steps fstMultiTapeTM0 w ≤ 2 * w.length + 2 := by\n",
    ),
    (
        "W19_multi_tape_p_sub_np_drops_hL",
        "theorem multiTape_p_sub_np {L : List Bool → Prop} (hL : InP multiTapeTm0CostModel L) :\n    NP multiTapeTm0CostModel tpair L :=\n",
        "theorem multiTape_p_sub_np {L : List Bool → Prop} :\n    NP multiTapeTm0CostModel tpair L :=\n",
    ),
    (
        "W20_closed_carrier_drops_hclosed",
        "theorem closedCarrier_behavioralEq_iff {State Context Readout : Type _}\n    (action action' : Context → State → State)\n    (observe observe' : State → Readout)\n    (Active : State → Prop)\n    (hclosed : ClosedCarrier action Active)\n    (hact : ∀ (c : Context) (s : State), Active s → action' c s = action c s)\n",
        "theorem closedCarrier_behavioralEq_iff {State Context Readout : Type _}\n    (action action' : Context → State → State)\n    (observe observe' : State → Readout)\n    (Active : State → Prop)\n    (hact : ∀ (c : Context) (s : State), Active s → action' c s = action c s)\n",
    ),
    (
        "W21_guard_multi_tape_wrong_reject_symbol",
        "theorem guardMultiTapeTM0_out (c k : Nat) (e : MultiTapeTM0) (x y : List Bool) :\n    multiTapeTm0CostModel.out (guardMultiTapeTM0 c k e) (tpair x y) =\n      if y.length ≤ c * (x.length + 1) ^ k then multiTapeTm0CostModel.out e (tpair x y) else [] := by",
        "theorem guardMultiTapeTM0_out (c k : Nat) (e : MultiTapeTM0) (x y : List Bool) :\n    multiTapeTm0CostModel.out (guardMultiTapeTM0 c k e) (tpair x y) =\n      if y.length ≤ c * (x.length + 1) ^ k then multiTapeTm0CostModel.out e (tpair x y) else [true] := by",
    ),
    (
        "W22_multi_tape_np_preimage_drops_poly_h",
        "theorem multiTape_np_preimage {L : List Bool → Prop}\n    (hL : NP multiTapeTm0CostModel tpair L) {h : multiTapeTm0CostModel.Prog}\n    (hh : PolyProg multiTapeTm0CostModel h) :\n    NP multiTapeTm0CostModel tpair (fun w => L (multiTapeTm0CostModel.out h w)) :=",
        "theorem multiTape_np_preimage {L : List Bool → Prop}\n    (hL : NP multiTapeTm0CostModel tpair L) {h : multiTapeTm0CostModel.Prog} :\n    NP multiTapeTm0CostModel tpair (fun w => L (multiTapeTm0CostModel.out h w)) :=",
    ),
    (
        "W23_exp_clock_lower_bound_exponent_plus_one",
        "theorem expClockMultiTapeTM0_steps_ge (x : List Bool) :\n    2 ^ x.length ≤ multiTapeTm0CostModel.steps expClockMultiTapeTM0 x := by",
        "theorem expClockMultiTapeTM0_steps_ge (x : List Bool) :\n    2 ^ (x.length + 1) ≤ multiTapeTm0CostModel.steps expClockMultiTapeTM0 x := by",
    ),
    (
        "W24_exp_clock_drops_negation_claims_poly",
        "theorem expClockMultiTapeTM0_not_polyProg :\n    ¬ PolyProg multiTapeTm0CostModel expClockMultiTapeTM0 := by",
        "theorem expClockMultiTapeTM0_not_polyProg :\n    PolyProg multiTapeTm0CostModel expClockMultiTapeTM0 := by",
    ),
    (
        "W25_closed_subcarrier_shrink_drops_h_closed",
        "theorem closedSubcarrier_shrink_behavioralEq_iff {Context State SubState Obs : Type}\n    (action : Context → State → State) (observe : State → Obs)\n    (subAction : Context → SubState → SubState) (subObs : SubState → Obs)\n    (incl : SubState → State)\n    (h_closed : ∀ c u, action c (incl u) = incl (subAction c u))\n    (h_obs : ∀ u, observe (incl u) = subObs u)\n    (u v : SubState) :",
        "theorem closedSubcarrier_shrink_behavioralEq_iff {Context State SubState Obs : Type}\n    (action : Context → State → State) (observe : State → Obs)\n    (subAction : Context → SubState → SubState) (subObs : SubState → Obs)\n    (incl : SubState → State)\n    (h_obs : ∀ u, observe (incl u) = subObs u)\n    (u v : SubState) :",
    ),
    (
        "W26_non_closed_shrink_drops_negation",
        "theorem nonClosedShrink_breaks_behavioralEq :\n    ¬ BehavioralEq nonClosedAct nonClosedObs ⟨0, by decide⟩ ⟨1, by decide⟩ ∧\n      BehavioralEq clampedSubAct clampedSubObs ⟨0, by decide⟩ ⟨1, by decide⟩ := by",
        "theorem nonClosedShrink_breaks_behavioralEq :\n    BehavioralEq nonClosedAct nonClosedObs ⟨0, by decide⟩ ⟨1, by decide⟩ ∧\n      BehavioralEq clampedSubAct clampedSubObs ⟨0, by decide⟩ ⟨1, by decide⟩ := by",
    ),
    (
        "W27_closure_eval_drops_hFix",
        "theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr) (hFix : Fixes n T) :\n    ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p := by\n",
        "theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr) :\n    ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p := by\n",
    ),
    (
        "W28_fixes_iff_drops_consistent",
        "theorem fixes_iff_closureEval_acquires (n : Nat) (T : Tr) :\n    Fixes n T ↔ ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p :=\n",
        "theorem fixes_iff_closureEval_acquires (n : Nat) (T : Tr) :\n    Fixes n T ↔ ∀ p : Nat → Nat, Sharp n (closureEval T) p :=\n",
    ),
    (
        "W29_sameT_claims_sharp_on_transitive_chain",
        "theorem sameT_not_sharp_on_transitive_chain :\n    Fixes 3 chainTr012 ∧\n    Sharp 3 (closureEval chainTr012) (fun _ => 0) ∧\n    ¬ Sharp 3 (sameT chainTr012) (fun _ => 0) :=\n",
        "theorem sameT_not_sharp_on_transitive_chain :\n    Fixes 3 chainTr012 ∧\n    Sharp 3 (closureEval chainTr012) (fun _ => 0) ∧\n    Sharp 3 (sameT chainTr012) (fun _ => 0) :=\n",
    ),
    (
        "W30_promised_proto_drops_atMostClasses",
        "theorem promisedProto_acquires_atMostN (n N : Nat) (hN1 : 1 ≤ N) (hNn : N ≤ n)\n    (p : Nat → Nat) (hp : AtMostClasses n N p) :\n    Sharp n (promisedEval n N (runP (promisedProto n N) p (promisedCount n N))) p := by\n",
        "theorem promisedProto_acquires_atMostN (n N : Nat) (hN1 : 1 ≤ N) (hNn : N ≤ n)\n    (p : Nat → Nat) :\n    Sharp n (promisedEval n N (runP (promisedProto n N) p (promisedCount n N))) p := by\n",
    ),
    (
        "W31_promised_proto_insufficient_budget",
        "theorem promisedProto_acquires_atMostN (n N : Nat) (hN1 : 1 ≤ N) (hNn : N ≤ n)\n    (p : Nat → Nat) (hp : AtMostClasses n N p) :\n    Sharp n (promisedEval n N (runP (promisedProto n N) p (promisedCount n N))) p := by\n",
        "theorem promisedProto_acquires_atMostN (n N : Nat) (hN1 : 1 ≤ N) (hNn : N ≤ n)\n    (p : Nat → Nat) (hp : AtMostClasses n N p) :\n    Sharp n (promisedEval n N (runP (promisedProto n N) p (promisedCount n N - 1))) p := by\n",
    ),
    (
        "W32_atMostTwo_cost_wrong_closed_form",
        "        Sharp n (rl (runP pol p (promisedCount n 2))) p) ∧\n    promisedCount n 2 = n - 1 := by\n",
        "        Sharp n (rl (runP pol p (promisedCount n 2))) p) ∧\n    promisedCount n 2 = n := by\n",
    ),
];

#[test]
fn wave1_wave2_mutation_anchors() {
    assert!(FERMAT_HARNESS.prebuild.is_none());
    assert!(REPAIR_HARNESS.prebuild.is_none());
    assert!(PACKAGE_HARNESS.prebuild.is_none());
    assert_eq!(FERMAT_MUTATIONS.len(), 3);
    assert_eq!(REPAIR_MUTATIONS.len(), 5);
    assert_eq!(PACKAGE_MUTATIONS.len(), 32);
    assert_eq!(
        FERMAT_MUTATIONS.len() + REPAIR_MUTATIONS.len() + PACKAGE_MUTATIONS.len(),
        40
    );

    FERMAT_HARNESS.assert_table_well_formed(FERMAT_MUTATIONS);
    REPAIR_HARNESS.assert_table_well_formed(REPAIR_MUTATIONS);
    PACKAGE_HARNESS.assert_table_well_formed(PACKAGE_MUTATIONS);
}

#[test]
fn wave1_wave2_originals_compile() {
    if !gate_on("wave1_wave2_originals_compile") {
        return;
    }
    ensure_wave_prebuild();
    FERMAT_HARNESS.assert_original_compiles();
    REPAIR_HARNESS.assert_original_compiles();
    PACKAGE_HARNESS.assert_original_compiles();
}

#[test]
fn fermat_primes_mutations_fail_to_compile() {
    if !gate_on("fermat_primes_mutations_fail_to_compile") {
        return;
    }
    ensure_wave_prebuild();
    FERMAT_HARNESS.assert_mutations_fail(FERMAT_MUTATIONS);
}

#[test]
fn incremental_f2_repair_mutations_fail_to_compile() {
    if !gate_on("incremental_f2_repair_mutations_fail_to_compile") {
        return;
    }
    ensure_wave_prebuild();
    REPAIR_HARNESS.assert_mutations_fail(REPAIR_MUTATIONS);
}

#[test]
fn witnessed_package_composition_mutations_fail_to_compile() {
    if !gate_on("witnessed_package_composition_mutations_fail_to_compile") {
        return;
    }
    ensure_wave_prebuild();
    PACKAGE_HARNESS.assert_mutations_fail(PACKAGE_MUTATIONS);
}
