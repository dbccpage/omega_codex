import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.BetaOnLines

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p)
include hX

theorem TVk_letterAlpha_on_lines (h3 : 3 ≤ qq X) :
    TVk X om 1 (LetterAlpha X h3) (Polynomial.X * (Polynomial.X - C (cK X om 1))) =
        C (-1) * (Polynomial.X * (Polynomial.X - C (cK X om 1))) ∧
    TVk X om 1 (LetterAlpha X h3) (Polynomial.X * (Polynomial.X - C 1)) =
        C (-1) * (Polynomial.X * (Polynomial.X - C (cK X om 1))) +
          C (cK X om 1 - 1) * (Polynomial.X * (Polynomial.X - C 1)) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  have hnc := neg_c_pow_q_sub_one h
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 (qq X - 1) 1 (qq X - 1) (by omega) (by omega) (by omega)
  have hT : ∀ y, TVk X om 1 (LetterAlpha X h3) y = ContractLetter (qq X) (qq X - 1) 1 (qq X - 1) (cK X om 1) y := by
    intro y; rw [letterOperator_levelOne_eq_contract X hX om]; unfold LetterAlpha; rw [d0, d1, d2]
  have e1 : TVk X om 1 (LetterAlpha X h3) (Polynomial.X * (Polynomial.X - C (cK X om 1))) =
      C (-1) * (Polynomial.X * (Polynomial.X - C (cK X om 1))) := by
    rw [hT]; exact contractLetter_X_mul_X_sub_C h
  have eX : TVk X om 1 (LetterAlpha X h3) Polynomial.X = Polynomial.X * (Polynomial.X - C 1) := by
    rw [hT, ContractLetter]
    have : (Polynomial.X : (BaseWittLevelRing X om 1)[X]) ^ (qq X - 1) * (Polynomial.X - C 1) ^ 1 *
        (Polynomial.X - C (cK X om 1)) ^ (qq X - 1) * Polynomial.X =
        Polynomial.X ^ (qq X - 1) * (Polynomial.X - C (cK X om 1)) ^ (qq X - 1) *
          (Polynomial.X * (Polynomial.X - C 1)) := by ring
    rw [this]
    exact contract_pow_mul_eq_self_of_mem_spanXXSq (by omega) h.auxCountIdentity hnc (X_mul_X_sub_C_mem_spanXXSq _)
  refine ⟨e1, ?_⟩
  have hs : (Polynomial.X : (BaseWittLevelRing X om 1)[X]) * (Polynomial.X - C 1) =
      Polynomial.X * (Polynomial.X - C (cK X om 1)) + (cK X om 1 - 1) • Polynomial.X := by
    rw [smul_eq_C_mul, map_sub, map_one]; ring
  conv_lhs => rw [hs, map_add, map_smul, e1, eX, smul_eq_C_mul]

theorem TVk_letterGamma_on_lines (h3 : 3 ≤ qq X) :
    TVk X om 1 (LetterGamma X h3) (Polynomial.X * (Polynomial.X - C 1)) =
        C (-cK X om 1) * (Polynomial.X * (Polynomial.X - C 1)) ∧
    TVk X om 1 (LetterGamma X h3) (Polynomial.X * (Polynomial.X - C (cK X om 1))) =
        C (-cK X om 1) * (Polynomial.X * (Polynomial.X - C 1)) +
          C (1 - cK X om 1) * (Polynomial.X * (Polynomial.X - C (cK X om 1))) := by
  have h := coefficientRingHypotheses_baseWittLevelRing X hX om
  obtain ⟨d0, d1, d2⟩ := letterOfDigits_val X h3 (qq X - 1) (qq X - 1) 1 (by omega) (by omega) (by omega)
  have hT : ∀ y, TVk X om 1 (LetterGamma X h3) y = ContractLetter (qq X) (qq X - 1) (qq X - 1) 1 (cK X om 1) y := by
    intro y; rw [letterOperator_levelOne_eq_contract X hX om]; unfold LetterGamma; rw [d0, d1, d2]
  have e1 : TVk X om 1 (LetterGamma X h3) (Polynomial.X * (Polynomial.X - C 1)) =
      C (-cK X om 1) * (Polynomial.X * (Polynomial.X - C 1)) := by
    rw [hT]; exact contractLetter_X_mul_X_sub_one h
  have hn1 : (-(1 : BaseWittLevelRing X om 1)) ^ (qq X - 1) = 1 := h.neg1
  have eX : TVk X om 1 (LetterGamma X h3) Polynomial.X = Polynomial.X * (Polynomial.X - C (cK X om 1)) := by
    rw [hT, ContractLetter]
    have : (Polynomial.X : (BaseWittLevelRing X om 1)[X]) ^ (qq X - 1) * (Polynomial.X - C 1) ^ (qq X - 1) *
        (Polynomial.X - C (cK X om 1)) ^ 1 * Polynomial.X =
        Polynomial.X ^ (qq X - 1) * (Polynomial.X - C 1) ^ (qq X - 1) *
          (Polynomial.X * (Polynomial.X - C (cK X om 1))) := by ring
    rw [this]
    exact contract_pow_mul_eq_self_of_mem_spanXXSq (by omega) h.fr1 hn1 (X_mul_X_sub_C_mem_spanXXSq _)
  refine ⟨e1, ?_⟩
  have hs : (Polynomial.X : (BaseWittLevelRing X om 1)[X]) * (Polynomial.X - C (cK X om 1)) =
      Polynomial.X * (Polynomial.X - C 1) + (1 - cK X om 1) • Polynomial.X := by
    rw [smul_eq_C_mul, map_sub, map_one]; ring
  conv_lhs => rw [hs, map_add, map_smul, e1, eX, smul_eq_C_mul]

end Hzk
end G
end PadicSections
