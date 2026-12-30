import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.Letters
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialContraction.WordNonzero

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem letterOperator_levelOne_eq_contract (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (d : SiV X) (P : (BaseWittLevelRing X om 1)[X]) :
    TVk X om 1 d P = ContractLetter (qq X) (d 0).val (d 1).val (d 2).val (cK X om 1) P := by
  show contract (positiveFieldSize X) (ThreePointPowerPolynomial X om 1 d * P) = _
  rw [qv_eq_qq_of_srcAx X hX om, ThreePointPowerPolynomial]
  simp only [Nat.sub_self, pow_zero, pow_one, ContractLetter, map_one]

theorem one_sub_pow_pred_eq_one_and_sub_one_pow_pred_eq_one (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    (1 - cK X om 1) ^ (qq X - 1) = 1 ∧ (cK X om 1 - 1) ^ (qq X - 1) = 1 := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  obtain ⟨f, hf, hqf⟩ := exists_qq_eq_prime_pow X hX
  have := nontrivial_Wv_one X hX om
  haveI : CharP (BaseWittLevelRing X om 1) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (natCast_prime_baseWittLevelRing_one X om)
  have hcq : cK X om 1 ^ qq X = cK X om 1 := cK_pow_qq X hX om 1
  have h1 : (1 - cK X om 1) ^ qq X = 1 - cK X om 1 := by
    rw [hqf, sub_pow_char_pow, one_pow, ← hqf, hcq]
  have hu : IsUnit (1 - cK X om 1) := by
    have : 1 - cK X om 1 = -(cK X om 1 - 1) := by ring
    rw [this]; exact h.c1u.neg
  have hq1 : 1 ≤ qq X := by have := h.q3; omega
  have e1 : (1 - cK X om 1) ^ (qq X - 1) = 1 := by
    obtain ⟨u, hu'⟩ := hu
    have : (1 - cK X om 1) ^ (qq X - 1) * (1 - cK X om 1) = 1 * (1 - cK X om 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hq1, h1, one_mul]
    rw [← hu'] at this ⊢
    exact (Units.mul_left_inj u).mp this
  refine ⟨e1, ?_⟩
  have : cK X om 1 - 1 = (-1) * (1 - cK X om 1) := by ring
  rw [this, mul_pow, h.neg1, e1, one_mul]

variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p)
include hX

theorem TVk_letterBeta_on_lines (h3 : 3 ≤ qq X) :
    TVk X om 1 (LetterBeta X h3) (Polynomial.X * (Polynomial.X - C (cK X om 1))) =
        Polynomial.X * (Polynomial.X - C (cK X om 1)) ∧
    TVk X om 1 (LetterBeta X h3) (Polynomial.X * (Polynomial.X - C 1)) =
        C (cK X om 1) * (Polynomial.X * (Polynomial.X - C 1)) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  obtain ⟨u1, u2⟩ := one_sub_pow_pred_eq_one_and_sub_one_pow_pred_eq_one X hX om
  have hnc := neg_c_pow_q_sub_one h
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 1 (qq X - 1) (qq X - 1) (by omega) (by omega) (by omega)
  have hT : ∀ y, TVk X om 1 (LetterBeta X h3) y = ContractLetter (qq X) 1 (qq X - 1) (qq X - 1) (cK X om 1) y := by
    intro y; rw [letterOperator_levelOne_eq_contract X hX om]; unfold LetterBeta; rw [d0, d1, d2]
  have hm : ∀ y ∈ SpanXXSq (BaseWittLevelRing X om 1), ContractLetter (qq X) 1 (qq X - 1) (qq X - 1) (cK X om 1) y ∈ SpanXXSq (BaseWittLevelRing X om 1) :=
    fun y hy => contractLetter_mem_spanXXSq _ (by omega) (by omega) (by omega) (by omega) hy
  have e1 : ∀ y, eval 1 (ContractLetter (qq X) 1 (qq X - 1) (qq X - 1) (cK X om 1) y) = eval 1 y := by
    intro y; rw [eval_one_contractLetter h, h.neg1, u1, one_mul, one_mul]
  have ec : ∀ y, eval (cK X om 1) (ContractLetter (qq X) 1 (qq X - 1) (qq X - 1) (cK X om 1) y) =
      cK X om 1 * eval (cK X om 1) y := by
    intro y; rw [eval_c_contractLetter h, hnc, u2]; simp only [pow_one, mul_one, one_mul]
  constructor
  · rw [hT]
    apply eq_of_mem_spanXXSq_of_eval_eq h.cu h.c1u (hm _ (X_mul_X_sub_C_mem_spanXXSq _)) (X_mul_X_sub_C_mem_spanXXSq _)
    · rw [e1]
    · rw [ec]; simp
  · rw [hT]
    have hmem : C (cK X om 1) * (Polynomial.X * (Polynomial.X - C 1)) ∈ SpanXXSq (BaseWittLevelRing X om 1) :=
      Submodule.smul_of_tower_mem _ (cK X om 1) (X_mul_X_sub_C_mem_spanXXSq (1 : BaseWittLevelRing X om 1)) |> fun h' => by
        rw [← smul_eq_C_mul]; exact h'
    apply eq_of_mem_spanXXSq_of_eval_eq h.cu h.c1u (hm _ (X_mul_X_sub_C_mem_spanXXSq _)) hmem
    · rw [e1]; simp
    · rw [ec]; simp

end Hzk
end G
end PadicSections
