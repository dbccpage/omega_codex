import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.IdempotentWord
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.BetaOnLines

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (h3 : 3 ≤ qq X)
include hX

theorem eval_apply_letterBeta_level_one (y : (BaseWittLevelRing X om 1)[X]) (hy : y ∈ SpanXXSq (BaseWittLevelRing X om 1)) :
    TVk X om 1 (LetterBeta X h3) y ∈ SpanXXSq (BaseWittLevelRing X om 1) ∧
      eval 1 (TVk X om 1 (LetterBeta X h3) y) = eval 1 y ∧
      eval (cK X om 1) (TVk X om 1 (LetterBeta X h3) y) = cK X om 1 * eval (cK X om 1) y := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  obtain ⟨u1, u2⟩ := one_sub_pow_pred_eq_one_and_sub_one_pow_pred_eq_one X hX om
  have hnc := neg_c_pow_q_sub_one h
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
  have hT : TVk X om 1 (LetterBeta X h3) y = ContractLetter (qq X) 1 (qq X - 1) (qq X - 1) (cK X om 1) y := by
    rw [letterOperator_levelOne_eq_contract X hX om]; unfold LetterBeta; rw [d0, d1, d2]
  rw [hT]
  refine ⟨contractLetter_mem_spanXXSq _ (by omega) (by omega) (by omega) (by omega) hy, ?_, ?_⟩
  · rw [eval_one_contractLetter h, h.neg1, u1, one_mul, one_mul]
  · rw [eval_c_contractLetter h, hnc, u2]; simp only [pow_one, mul_one, one_mul]

theorem betaLetter_pow_fixes_span_X_X_sq (N : ℕ) (hN : (qq X - 1) ∣ N) (y : (BaseWittLevelRing X om 1)[X]) (hy : y ∈ SpanXXSq (BaseWittLevelRing X om 1)) :
    (TVk X om 1 (LetterBeta X h3) ^ N) y = y := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  have key : ∀ k, (TVk X om 1 (LetterBeta X h3) ^ k) y ∈ SpanXXSq (BaseWittLevelRing X om 1) ∧
      eval 1 ((TVk X om 1 (LetterBeta X h3) ^ k) y) = eval 1 y ∧
      eval (cK X om 1) ((TVk X om 1 (LetterBeta X h3) ^ k) y) = cK X om 1 ^ k * eval (cK X om 1) y := by
    intro k
    induction k with
    | zero => simp [hy]
    | succ k ih =>
      obtain ⟨h1, h2, h4⟩ := ih
      obtain ⟨g1, g2, g4⟩ := eval_apply_letterBeta_level_one X hX om h3 _ h1
      rw [pow_succ' (TVk X om 1 (LetterBeta X h3)) k, Module.End.mul_apply]
      exact ⟨g1, by rw [g2, h2], by rw [g4, h4, pow_succ' (cK X om 1) k, mul_assoc]⟩
  obtain ⟨h1, h2, h4⟩ := key N
  obtain ⟨m, rfl⟩ := hN
  have hc : cK X om 1 ^ ((qq X - 1) * m) = 1 := by rw [pow_mul, h.cq, one_pow]
  exact eq_of_mem_spanXXSq_of_eval_eq h.cu h.c1u h1 hy h2 (by rw [h4, hc, one_mul])

theorem map_replicate_letterBeta_level_one_eq_spanXXSq (N : ℕ) (hN1 : 1 ≤ N) (hN : (qq X - 1) ∣ N) :
    TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 (List.replicate N (LetterBeta X h3))) ((TargetPolynomialModel X om).L 1) =
      SpanXXSq (BaseWittLevelRing X om 1) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  haveI := nontrivial_Wv_one X hX om
  set T := TVk X om 1 (LetterBeta X h3) with hTdef
  have hT1 : ∀ x ∈ Polynomial.degreeLT (BaseWittLevelRing X om 1) 4, T x ∈ SpanXXSq (BaseWittLevelRing X om 1) := by
    intro x hx
    obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
    rw [hTdef, letterOperator_levelOne_eq_contract X hX om]; unfold LetterBeta; rw [d0, d1, d2]
    exact contractLetter_mem_spanXXSq_of_natDegree_le_three _ (by omega) le_rfl (by omega) (natDegree_le_three_of_mem_degreeLT_four hx)
  have hTi : ∀ i, ∀ y ∈ SpanXXSq (BaseWittLevelRing X om 1), (T ^ i) y ∈ SpanXXSq (BaseWittLevelRing X om 1) := by
    intro i
    induction i with
    | zero => intro y hy; simpa using hy
    | succ i ih =>
      intro y hy
      rw [pow_succ' T i, Module.End.mul_apply]
      exact (eval_apply_letterBeta_level_one X hX om h3 _ (ih y hy)).1
  have key : ⨅ m : ℕ, (Polynomial.degreeLT (BaseWittLevelRing X om 1) 4).map ((T ^ N) ^ m) = SpanXXSq (BaseWittLevelRing X om 1) := by
    apply iInf_map_pow_eq_of_surjOn _ _ _ 1 spanXXSq_le_degreeLT_four
    · intro x hx
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [pow_one (T ^ (k + 1)), pow_succ T k, Module.End.mul_apply]
      exact hTi k _ (hT1 x hx)
    · intro y hy
      exact ⟨y, hy, betaLetter_pow_fixes_span_X_X_sq X hX om h3 N hN y hy⟩
  rw [polyWordOperator_eq, polyWordOperator_rep]
  show ⨅ m : ℕ, (Polynomial.degreeLT (BaseWittLevelRing X om 1) (3 * qq X ^ (1 - 1) + 1)).map ((T ^ N) ^ m) = _
  have e4 : 3 * qq X ^ (1 - 1) + 1 = 4 := by simp
  rw [e4]
  exact key

end Hzk
end G
end PadicSections
