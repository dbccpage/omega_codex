import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.NetMember

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]

theorem valuation_constant_le_one_at_place (Y : F →ₐ[k] K₁) (P : HPlace k K₁) (c : k) :
    P.1.valuation (algebraMap k K₁ c) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  have := VBelowMap.mem Y P c
  simpa [VBs] using this

theorem member_apply_zP_eq_zero [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁)
    (Y : F →ₐ[k] K₁) (P : HPlace k K₁) (y g : F) (F₀ M : HDiv k F) (s : Fin 3 → k)
    (hM : IsDivOf k F (E3a y g s) (M - F₀)) (hF0 : F₀ (VBelowMap.placeBelowAlongEmbedding hF hK Y P) = 0)
    (he : MvPolynomial.eval s (EvaluationFormAtPlace Y y g P) ≠ 0) : M (VBelowMap.placeBelowAlongEmbedding hF hK Y P) = 0 := by
  unfold EvaluationFormAtPlace at he
  split_ifs at he with h
  swap
  · simp at he
  set a := h.choose
  set b := h.choose_spec.choose
  have ha : VValAt P (Y y) a := h.choose_spec.choose_spec.1
  have hb : VValAt P (Y g) b := h.choose_spec.choose_spec.2
  simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at he
  set c : k := s 0 + a * s 1 + b * s 2 with hc
  have hc0 : c ≠ 0 := he
  have hYa : Y (E3a y g s) - algebraMap k K₁ c =
      algebraMap k K₁ (s 1) * (Y y - algebraMap k K₁ a) + algebraMap k K₁ (s 2) * (Y g - algebraMap k K₁ b) := by
    simp only [E3a, map_add, map_mul, AlgHom.commutes, hc]
    ring
  have hlt : P.1.valuation (Y (E3a y g s) - algebraMap k K₁ c) < 1 := by
    rw [hYa]
    apply Valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_constant_le_one_at_place Y P _)) ha
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_constant_le_one_at_place Y P _)) hb
  have hcv : P.1.valuation (algebraMap k K₁ c) = 1 := by
    apply le_antisymm (valuation_constant_le_one_at_place Y P c)
    have h2 := valuation_constant_le_one_at_place Y P c⁻¹
    rw [map_inv₀, map_inv₀] at h2
    have hne : P.1.valuation (algebraMap k K₁ c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).2 hc0
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2
  have hY1 : P.1.valuation (Y (E3a y g s)) = 1 := by
    have hsum : Y (E3a y g s) = algebraMap k K₁ c + (Y (E3a y g s) - algebraMap k K₁ c) := by ring
    rw [hsum]
    exact (Valuation.map_add_eq_of_lt_left _ (by rw [hcv]; exact hlt)).trans hcv
  set V := VBelowMap.placeBelowAlongEmbedding hF hK Y P
  have hV1 : V.1.valuation (E3a y g s) = 1 := by
    have hmem : ∀ x : F, x ∈ V.1 ↔ P.1.valuation (Y x) ≤ 1 := by
      intro x
      rw [ValuationSubring.valuation_le_one_iff]
      rfl
    have h1 : V.1.valuation (E3a y g s) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff, hmem, hY1]
    have h2 : V.1.valuation (E3a y g s)⁻¹ ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff, hmem, map_inv₀, map_inv₀, hY1, inv_one]
    rw [map_inv₀] at h2
    have hne : V.1.valuation (E3a y g s) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      intro h0
      rw [h0, map_zero, map_zero] at hY1
      exact zero_ne_one hY1
    apply le_antisymm h1
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h2
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have hd := hM V t ht
  rw [hV1] at hd
  have h0 : ((M - F₀) V : ℤ) = 0 := by
    apply (zpow_right_strictAnti₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).injective
    change V.1.valuation t ^ ((M - F₀) V) = V.1.valuation t ^ (0 : ℤ)
    rw [← hd, zpow_zero]
  have : M V - F₀ V = 0 := by simpa using h0
  rw [hF0] at this
  simpa using this

end G
end PadicSections

end
