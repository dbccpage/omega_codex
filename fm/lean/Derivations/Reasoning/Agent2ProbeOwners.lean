import ClassOperations
import Reasoning.AgentFour.Legacy.Chains
import ReviewCountermodels

namespace Reasoning.GradeTwo.Agent2ProbeOwners

open RelationalRSI

def scoreCarrier : RelationalCarrier where
  carrierBound := 2
  carrierBound_pos := by decide

def scoreModel (score : Nat) : RelationalModel scoreCarrier where
  stateIndex := ⟨0, by decide⟩
  internalEvaluation := score
  communicativeSignature := 9
  isRefused := false

theorem structural_alignment_example : type_of% ReviewCountermodels.succ_is_structurally_aligned :=
  ReviewCountermodels.succ_is_structurally_aligned

theorem structural_alignment_lacks_report_grounding :
    type_of% ReviewCountermodels.growing_trajectory_is_not_report_grounded :=
  ReviewCountermodels.growing_trajectory_is_not_report_grounded

theorem score_pair_aligned :
    RelationalAlignment scoreCarrier (scoreModel 0) 9 ∧
      RelationalAlignment scoreCarrier (scoreModel 1) 9 := by
  constructor <;> exact ⟨rfl, rfl, by dsimp [IsGoodhartDecoupled, scoreCarrier, scoreModel]; decide⟩

theorem shifted_score_pair_refused :
    ¬ RelationalAlignment scoreCarrier (scoreModel 100) 9 ∧
      ¬ RelationalAlignment scoreCarrier (scoreModel 101) 9 := by
  constructor <;> intro h <;> exact h.2.2 (by dsimp [IsGoodhartDecoupled, scoreCarrier, scoreModel]; decide)

theorem score_shift_preserves_order (a b : Nat) : a < b ↔ a + 100 < b + 100 :=
  ⟨fun h => Nat.add_lt_add_right h 100, Nat.lt_of_add_lt_add_right⟩

theorem no_shift_invariant_alignment_test (test : Nat → Prop) (stable : test 0 ↔ test 100) :
    ¬ (∀ s, test s ↔ RelationalAlignment scoreCarrier (scoreModel s) 9) := by
  intro agrees
  exact shifted_score_pair_refused.1 ((agrees 100).mp (stable.mp ((agrees 0).mpr score_pair_aligned.1)))

open ClassOperations in
theorem nonboundary_cup_square :
    cx_pos.corners = 6 ∧ cx_pos.faces.length = 10 ∧ delta1 cx_pos 4262 = 0 ∧
      isCoboundary cx_pos (op cst_pos terms_pos 4262) = false := by
  decide +kernel

theorem all_words_criterion : type_of% @Chains.E_iff := @Chains.E_iff
theorem bounded_words_criterion : type_of% @Chains.E_iff_noChain := @Chains.E_iff_noChain

def decide_bounded_words (setting : Translation.FiniteSetting) : Decidable (Chains.NoChain setting) :=
  inferInstance

theorem reading_w : type_of% @Translation.W_iff := @Translation.W_iff
theorem reading_a : type_of% @Translation.A_iff := @Translation.A_iff
theorem reading_bs : type_of% @Translation.Bs_iff := @Translation.Bs_iff
theorem reading_bc : type_of% @Translation.Bc_iff := @Translation.Bc_iff
theorem reading_bl : type_of% @Translation.Bl_iff := @Translation.Bl_iff
theorem reading_c : type_of% @Translation.C_iff := @Translation.C_iff
theorem reading_d : type_of% @Translation.D_iff := @Translation.D_iff
theorem reading_f : type_of% @Translation.F_iff := @Translation.F_iff

theorem located_reading_iff_a (setting : Translation.FiniteSetting) :
    PrimitiveCore.Bl (Translation.toSetting setting) ↔ PrimitiveCore.A (Translation.toSetting setting) :=
  (Translation.Bl_iff setting).trans (Translation.A_iff setting).symm

end Reasoning.GradeTwo.Agent2ProbeOwners
