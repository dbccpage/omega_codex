import Reasoning.QuotientFactors
import Derivation.Counting
import Derivation.Ext
import Derivation.FormTransport
import Derivation.Initiality
import Aleph.«0.4.4.0.34.IsoBridge»
import Derivation.ResidualClosure
import Derivation.RuleBridge
import AntimorphicInvolution
import ConfluenceFlip
import Demo3ProtocolInvariants
import ExactRat.Linear
import Expressivity

/-! Recovered integer, quotient, regime, trace and rational results for OWE-4305–4354. -/
namespace Reasoning.RecoveredStructures

-- OWE-4305
theorem gellMannDecoherencePrimitiveDifference_eq_offdiagonal : type_of% @OmegaCore.gellMannDecoherencePrimitiveDifference_eq_offdiagonal :=
  @OmegaCore.gellMannDecoherencePrimitiveDifference_eq_offdiagonal

theorem gellMannDecoherencePrimitiveDifference_eq_zero_iff : type_of% @OmegaCore.gellMannDecoherencePrimitiveDifference_eq_zero_iff :=
  @OmegaCore.gellMannDecoherencePrimitiveDifference_eq_zero_iff

theorem gellMannDecoherencePrimitiveDifference_ne_zero_iff : type_of% @OmegaCore.gellMannDecoherencePrimitiveDifference_ne_zero_iff :=
  @OmegaCore.gellMannDecoherencePrimitiveDifference_ne_zero_iff

-- OWE-4306
theorem interferencePrimitiveDifference_eq : type_of% @OmegaCore.interferencePrimitiveDifference_eq :=
  @OmegaCore.interferencePrimitiveDifference_eq

theorem interference_nonzero_of_delta_nonzero : type_of% @OmegaCore.interference_nonzero_of_delta_nonzero :=
  @OmegaCore.interference_nonzero_of_delta_nonzero

-- OWE-4307
theorem product_defect_nonzero_of_nonfactor : type_of% @OmegaCore.product_defect_nonzero_of_nonfactor :=
  @OmegaCore.product_defect_nonzero_of_nonfactor

-- OWE-4308
theorem cptp_trace_norm_nonzero_of_residual : type_of% @OmegaCore.cptp_trace_norm_nonzero_of_residual :=
  @OmegaCore.cptp_trace_norm_nonzero_of_residual

-- OWE-4309
theorem authority_non_promotion_nonzero_of_unsealed : type_of% @OmegaCore.authority_non_promotion_nonzero_of_unsealed :=
  @OmegaCore.authority_non_promotion_nonzero_of_unsealed

-- OWE-4310
theorem threshold_repair_nonzero_of_unabsorbed : type_of% @OmegaCore.threshold_repair_nonzero_of_unabsorbed :=
  @OmegaCore.threshold_repair_nonzero_of_unabsorbed

-- OWE-4311
theorem holonomy_curvature_nonzero_of_nonabelian : type_of% @OmegaCore.holonomy_curvature_nonzero_of_nonabelian :=
  @OmegaCore.holonomy_curvature_nonzero_of_nonabelian

-- OWE-4312
theorem classical_limit_nonzero_of_unprojected : type_of% @OmegaCore.classical_limit_nonzero_of_unprojected :=
  @OmegaCore.classical_limit_nonzero_of_unprojected

-- OWE-4313
theorem contextuality_nonzero_of_parity_failure : type_of% @OmegaCore.contextuality_nonzero_of_parity_failure :=
  @OmegaCore.contextuality_nonzero_of_parity_failure

-- OWE-4315
theorem deltaCongruentMod_of_setoid_imp : type_of% @OmegaCore.PrimitiveDifference.deltaCongruentMod_of_setoid_imp :=
  @OmegaCore.PrimitiveDifference.deltaCongruentMod_of_setoid_imp

theorem deltaFactorMod_exists_of_setoid_imp : type_of% @OmegaCore.PrimitiveDifference.deltaFactorMod_exists_of_setoid_imp :=
  @OmegaCore.PrimitiveDifference.deltaFactorMod_exists_of_setoid_imp

-- OWE-4316
theorem boolAllZeroNonconstant_not_deltaCongruent : type_of% @OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_not_deltaCongruent :=
  @OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_not_deltaCongruent

theorem boolAllZeroNonconstant_no_factorization : type_of% @OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_factorization :=
  @OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_factorization

theorem boolAllZeroNonconstant_no_invariant_factorization : type_of% @OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_invariant_factorization :=
  @OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_invariant_factorization

-- OWE-4317
theorem invariantFactorMod_exists_iff_invariantCongruentMod : type_of% @Reasoning.QuotientFactors.invariantFactorMod_exists_iff_invariantCongruentMod :=
  @Reasoning.QuotientFactors.invariantFactorMod_exists_iff_invariantCongruentMod

theorem invariantCongruentMod_of_setoid_imp : type_of% @OmegaCore.PrimitiveDifference.invariantCongruentMod_of_setoid_imp :=
  @OmegaCore.PrimitiveDifference.invariantCongruentMod_of_setoid_imp

theorem invariantFactorMod_exists_of_setoid_imp : type_of% @OmegaCore.PrimitiveDifference.invariantFactorMod_exists_of_setoid_imp :=
  @OmegaCore.PrimitiveDifference.invariantFactorMod_exists_of_setoid_imp

theorem invariantFactorMod_pair_exists_iff_component_factors : type_of% @Reasoning.QuotientFactors.invariantFactorMod_pair_exists_iff_component_factors :=
  @Reasoning.QuotientFactors.invariantFactorMod_pair_exists_iff_component_factors

-- OWE-4318
theorem localGreenGlobalRed_pair_mod_obstruction : type_of% @OmegaCore.PrimitiveDifference.localGreenGlobalRed_pair_mod_obstruction :=
  @OmegaCore.PrimitiveDifference.localGreenGlobalRed_pair_mod_obstruction

theorem localGreenGlobalRed_pair_mod_obstruction_of_witness : type_of% @Reasoning.QuotientFactors.localGreenGlobalRed_pair_mod_obstruction_of_witness :=
  @Reasoning.QuotientFactors.localGreenGlobalRed_pair_mod_obstruction_of_witness

-- OWE-4319
theorem R2L_wf : type_of% @Derivation.R2L_wf :=
  @Derivation.R2L_wf

theorem R2F_wf : type_of% @Derivation.R2F_wf :=
  @Derivation.R2F_wf

-- OWE-4320
theorem index_le_strict_mono : type_of% @Derivation.index_le_strict_mono :=
  @Derivation.index_le_strict_mono

theorem index_le_of_strict (f : Nat → Nat) (h : ∀ j, f j < f (j + 1)) (i : Nat) :
    i ≤ f i :=
  Derivation.index_le_strict_mono f (i + 1) (fun j _ => h j) i (Nat.lt_succ_self i)

-- OWE-4321
theorem strict_bounded_length : type_of% @Derivation.strict_bounded_length :=
  @Derivation.strict_bounded_length

-- OWE-4322
theorem no_supply_round_bound : type_of% @Derivation.no_supply_round_bound :=
  @Derivation.no_supply_round_bound

-- OWE-4323
theorem applyDelta_ext : type_of% @Derivation.applyDelta_ext :=
  @Derivation.applyDelta_ext

-- OWE-4324
theorem derivable_ext : type_of% @Derivation.derivable_ext :=
  @Derivation.derivable_ext

theorem wfCtx_ext : type_of% @Derivation.wfCtx_ext :=
  @Derivation.wfCtx_ext

-- OWE-4325
theorem collapsed_ext : type_of% @Derivation.collapsed_ext :=
  @Derivation.collapsed_ext

theorem separable_ext : type_of% @Derivation.separable_ext :=
  @Derivation.separable_ext

-- OWE-4326
theorem renameForms_gf : type_of% @Derivation.renameForms_gf :=
  @Derivation.renameForms_gf

-- OWE-4327
theorem renameForms_arity : type_of% @Derivation.renameForms_arity :=
  @Derivation.renameForms_arity

-- OWE-4328
theorem collapsed_congr : type_of% @Derivation.collapsed_congr :=
  @Derivation.collapsed_congr

-- OWE-4329
theorem extension_retract_replay : type_of% @Initiality.extension_retract_replay :=
  @Initiality.extension_retract_replay

-- OWE-4330
theorem retract_section : type_of% @Initiality.retract_section :=
  @Initiality.retract_section

-- OWE-4331
theorem identity_iso_of_components (A B : Derivation.Regime)
    (hd : A.data = B.data) (hf : A.forms = B.forms)
    (hi : ∀ i, i ∈ A.insts ↔ i ∈ B.insts)
    (hr : ∀ f, f ∈ A.rules ↔ f ∈ B.rules)
    (hq : ∀ q, q ∈ A.reqs ↔ q ∈ B.reqs)
    (ha : ∀ q ∈ A.reqs, q.1 ≤ q.2) (hb : ∀ q ∈ B.reqs, q.1 ≤ q.2) :
    ∃ e : Derivation.Iso A B, e.dmap = id ∧ e.dinv = id ∧ e.fmap = id ∧ e.finv = id :=
  ⟨Derivation.Iso.of_components A B hd hf hi hr hq ha hb, rfl, rfl, rfl, rfl⟩

-- OWE-4332
theorem mapReq_eq_sortPair : type_of% @Derivation.mapReq_eq_sortPair :=
  @Derivation.mapReq_eq_sortPair

theorem sortPair_map_sortPair : type_of% @Derivation.sortPair_map_sortPair :=
  @Derivation.sortPair_map_sortPair

-- OWE-4333
theorem factorization_preserves_invariance : type_of% @ResidualClosure.factorization_preserves_invariance :=
  @ResidualClosure.factorization_preserves_invariance

-- OWE-4334
theorem applyDelta_dropRules : type_of% @Derivation.applyDelta_dropRules :=
  @Derivation.applyDelta_dropRules

-- OWE-4335
theorem applyDelta_rules_mono : type_of% @Derivation.applyDelta_rules_mono :=
  @Derivation.applyDelta_rules_mono

-- OWE-4336
theorem renameRegimeR_inv_pair : type_of% @Derivation.renameRegimeR_inv_pair :=
  @Derivation.renameRegimeR_inv_pair

-- OWE-4337
theorem stepE_impose_rename : type_of% @Derivation.stepE_impose_rename :=
  @Derivation.stepE_impose_rename

-- OWE-4338
theorem validCount_rename : type_of% @Derivation.validCount_rename :=
  @Derivation.validCount_rename

-- OWE-4339
theorem respond_reqs_ordered : type_of% @Derivation.respond_reqs_ordered :=
  @Derivation.respond_reqs_ordered

theorem applyDelta_reqs : type_of% @Derivation.applyDelta_reqs :=
  @Derivation.applyDelta_reqs

-- OWE-4340
theorem mapItem_length : type_of% @Derivation.mapItem_length :=
  @Derivation.mapItem_length

theorem formAritySum_map : type_of% @Derivation.formAritySum_map :=
  @Derivation.formAritySum_map

-- OWE-4341
theorem edge_involution_law : type_of% @MSSN.AntimorphicInvolution.edge_involution_law :=
  @MSSN.AntimorphicInvolution.edge_involution_law

-- OWE-4342
theorem path_concatenation_contravariant_nil : type_of% @MSSN.AntimorphicInvolution.path_concatenation_contravariant_nil :=
  @MSSN.AntimorphicInvolution.path_concatenation_contravariant_nil

-- OWE-4343
theorem starStep_from_nf : type_of% @SymbolGame.ConfluenceFlip.starStep_from_nf :=
  @SymbolGame.ConfluenceFlip.starStep_from_nf

-- OWE-4344
theorem step_r_mut_branch1 : type_of% @SymbolGame.ConfluenceFlip.step_r_mut_branch1 :=
  @SymbolGame.ConfluenceFlip.step_r_mut_branch1

theorem step_r_mut_branch2 : type_of% @SymbolGame.ConfluenceFlip.step_r_mut_branch2 :=
  @SymbolGame.ConfluenceFlip.step_r_mut_branch2

theorem ac_is_nf_mut : type_of% @SymbolGame.ConfluenceFlip.ac_is_nf_mut :=
  @SymbolGame.ConfluenceFlip.ac_is_nf_mut

theorem confluence_flip_diamond : type_of% @SymbolGame.ConfluenceFlip.confluence_flip_diamond :=
  @SymbolGame.ConfluenceFlip.confluence_flip_diamond

-- OWE-4345
theorem toy_hash_has_collision : type_of% @MSSN.Demo3Protocol.toy_hash_has_collision :=
  @MSSN.Demo3Protocol.toy_hash_has_collision

-- OWE-4346
theorem fuel_strictly_decreases : type_of% @MSSN.Demo3Protocol.fuel_strictly_decreases :=
  @MSSN.Demo3Protocol.fuel_strictly_decreases

-- OWE-4347
theorem trace_fuel_accounting : type_of% @MSSN.Demo3Protocol.trace_fuel_accounting :=
  @MSSN.Demo3Protocol.trace_fuel_accounting

theorem execution_bounded_by_fuel : type_of% @MSSN.Demo3Protocol.execution_bounded_by_fuel :=
  @MSSN.Demo3Protocol.execution_bounded_by_fuel

theorem valid_trace_step_index : type_of% @MSSN.Demo3Protocol.valid_trace_step_index :=
  @MSSN.Demo3Protocol.valid_trace_step_index

theorem no_step_from_zero_fuel : type_of% @MSSN.Demo3Protocol.no_step_from_zero_fuel :=
  @MSSN.Demo3Protocol.no_step_from_zero_fuel

-- OWE-4348
theorem exact_rat_div_sound : type_of% @ExactRat.QN.exact_rat_div_sound :=
  @ExactRat.QN.exact_rat_div_sound

-- OWE-4349
theorem eqv_refl : type_of% @ExactRat.Frac.eqv_refl :=
  @ExactRat.Frac.eqv_refl

theorem eqv_symm : type_of% @ExactRat.Frac.eqv_symm :=
  @ExactRat.Frac.eqv_symm

theorem eqv_trans : type_of% @ExactRat.Frac.eqv_trans :=
  @ExactRat.Frac.eqv_trans

theorem add_respects : type_of% @ExactRat.Frac.add_respects :=
  @ExactRat.Frac.add_respects

theorem neg_respects : type_of% @ExactRat.Frac.neg_respects :=
  @ExactRat.Frac.neg_respects

theorem mul_respects : type_of% @ExactRat.Frac.mul_respects :=
  @ExactRat.Frac.mul_respects

theorem inv_respects : type_of% @ExactRat.Frac.inv_respects :=
  @ExactRat.Frac.inv_respects

theorem pos_respects : type_of% @ExactRat.Frac.pos_respects :=
  @ExactRat.Frac.pos_respects

-- OWE-4350
theorem mul_inv_cancel : type_of% @ExactRat.QN.mul_inv_cancel :=
  @ExactRat.QN.mul_inv_cancel

theorem inv_zero : type_of% @ExactRat.QN.inv_zero :=
  @ExactRat.QN.inv_zero

-- OWE-4351
theorem pos_add : type_of% @ExactRat.QN.pos_add :=
  @ExactRat.QN.pos_add

theorem pos_mul : type_of% @ExactRat.QN.pos_mul :=
  @ExactRat.QN.pos_mul

theorem trichotomy : type_of% @ExactRat.QN.trichotomy :=
  @ExactRat.QN.trichotomy

theorem not_pos_and_pos_neg : type_of% @ExactRat.QN.not_pos_and_pos_neg :=
  @ExactRat.QN.not_pos_and_pos_neg

theorem not_pos_zero : type_of% @ExactRat.QN.not_pos_zero :=
  @ExactRat.QN.not_pos_zero

theorem lt_irrefl : type_of% @ExactRat.QN.lt_irrefl :=
  @ExactRat.QN.lt_irrefl

theorem lt_trans : type_of% @ExactRat.QN.lt_trans :=
  @ExactRat.QN.lt_trans

theorem lt_trichotomy : type_of% @ExactRat.QN.lt_trichotomy :=
  @ExactRat.QN.lt_trichotomy

theorem mul_pos : type_of% @ExactRat.QN.mul_pos :=
  @ExactRat.QN.mul_pos

open ExactRat in
theorem add_lt_add_right_iff (x y z : QN) : x + z < y + z ↔ x < y := by
  refine ⟨fun h => ?_, fun h => QN.add_lt_add_right h z⟩
  have h' := QN.add_lt_add_right h (-z)
  simpa only [QN.add_assoc, QN.add_neg_cancel, QN.add_zero] using h'

open ExactRat in
theorem cone_exclusive (x : QN) :
    ¬ (QN.Pos x ∧ x = 0) ∧ ¬ (x = 0 ∧ QN.Pos (-x)) ∧ ¬ (QN.Pos x ∧ QN.Pos (-x)) := by
  refine ⟨?_, ?_, QN.not_pos_and_pos_neg x⟩
  · rintro ⟨hp, rfl⟩
    exact QN.not_pos_zero hp
  · rintro ⟨rfl, hp⟩
    exact QN.not_pos_zero (QN.neg_zero ▸ hp)

-- OWE-4352
theorem add_comm : type_of% @ExactRat.QN.add_comm :=
  @ExactRat.QN.add_comm

theorem add_assoc : type_of% @ExactRat.QN.add_assoc :=
  @ExactRat.QN.add_assoc

theorem zero_add : type_of% @ExactRat.QN.zero_add :=
  @ExactRat.QN.zero_add

theorem add_zero : type_of% @ExactRat.QN.add_zero :=
  @ExactRat.QN.add_zero

theorem neg_add_cancel : type_of% @ExactRat.QN.neg_add_cancel :=
  @ExactRat.QN.neg_add_cancel

theorem add_neg_cancel : type_of% @ExactRat.QN.add_neg_cancel :=
  @ExactRat.QN.add_neg_cancel

theorem mul_comm : type_of% @ExactRat.QN.mul_comm :=
  @ExactRat.QN.mul_comm

theorem mul_assoc : type_of% @ExactRat.QN.mul_assoc :=
  @ExactRat.QN.mul_assoc

theorem one_mul : type_of% @ExactRat.QN.one_mul :=
  @ExactRat.QN.one_mul

theorem mul_one : type_of% @ExactRat.QN.mul_one :=
  @ExactRat.QN.mul_one

theorem zero_mul : type_of% @ExactRat.QN.zero_mul :=
  @ExactRat.QN.zero_mul

theorem mul_zero : type_of% @ExactRat.QN.mul_zero :=
  @ExactRat.QN.mul_zero

theorem mul_add : type_of% @ExactRat.QN.mul_add :=
  @ExactRat.QN.mul_add

theorem add_mul : type_of% @ExactRat.QN.add_mul :=
  @ExactRat.QN.add_mul

theorem zero_ne_one : type_of% @ExactRat.QN.zero_ne_one :=
  @ExactRat.QN.zero_ne_one

-- OWE-4353
theorem det_one_by_one : type_of% @ExactRat.det_one_by_one :=
  @ExactRat.det_one_by_one

theorem det_two_by_two : type_of% @ExactRat.det_two_by_two :=
  @ExactRat.det_two_by_two

-- OWE-4354
theorem expressivityNorm_nil : type_of% @OmegaCosmology.SymbolGame.expressivityNorm_nil :=
  @OmegaCosmology.SymbolGame.expressivityNorm_nil

theorem expressivityNorm_cons : type_of% @OmegaCosmology.SymbolGame.expressivityNorm_cons :=
  @OmegaCosmology.SymbolGame.expressivityNorm_cons

theorem expressivityNorm_nonneg : type_of% @OmegaCosmology.SymbolGame.expressivityNorm_nonneg :=
  @OmegaCosmology.SymbolGame.expressivityNorm_nonneg

end Reasoning.RecoveredStructures
