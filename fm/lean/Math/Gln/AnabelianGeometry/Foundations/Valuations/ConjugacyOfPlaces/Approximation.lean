import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.SeparatingInvariant
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.SeparatingTwoPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.ApproximationInduction

namespace PadicSections
namespace G

theorem finitePlaceApproximation_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : FinitePlaceApproximation p ka E A := by
  intro hS M W0 S h0 hSt hdiff
  have hR : ∀ W : ValuationSubring A, W ≠ ⊤ → ∀ x y : A, W.valuation x < 1 → y ≠ 0 →
      ∃ N : ℕ, W.valuation x ^ N < W.valuation y :=
    fun W hW => closurePlacesRankOne_holds p ka E A hS W hW
  have norms_le_uniformBound : ∀ W : ValuationSubring A, W ≠ ⊤ → ∃ e ∈ M, 1 < W.valuation e := by
    intro W hW
    obtain ⟨e, he⟩ := exists_algebraMap_not_mem_of_ne_top₂ hS W hW
    refine ⟨algebraMap E A e, M.algebraMap_mem e, ?_⟩
    rw [← ValuationSubring.valuation_le_one_iff] at he
    exact lt_of_not_ge he
  have hsmall : ∀ W : ValuationSubring A, W ≠ ⊤ → ∃ t ∈ M, W.valuation t < 1 ∧ t ≠ 0 := by
    intro W hW
    obtain ⟨e, heM, he⟩ := norms_le_uniformBound W hW
    have hne : e ≠ 0 := by rintro rfl; simp at he
    exact ⟨e⁻¹, M.inv_mem heM, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ he,
      inv_ne_zero hne⟩
  obtain ⟨t, htM, ht, ht0⟩ := hsmall W0 h0
  have hP : ∀ W ∈ S, ∃ b ∈ M.toSubfield, 1 < W0.valuation b ∧ W.valuation b < 1 := by
    intro W hW
    obtain ⟨s, hsM, hs, hs0⟩ := hsmall W (hSt W hW)
    obtain ⟨x, hxM, hx⟩ := hdiff W hW
    refine exists_separating_two_valuations M.toSubfield W0.valuation W.valuation (hR W0 h0) (hR W (hSt W hW))
      t s htM hsM ht ht0 hs hs0 x hxM ?_
    rwa [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]
  obtain ⟨e, heM, he⟩ := norms_le_uniformBound W0 h0
  obtain ⟨b, hbM, hb0, hbS⟩ := exists_one_lt_valuation_forall_lt_one M.toSubfield W0 S
    (fun W hW => hR W (hSt W hW)) e heM he hP
  have hb0' : W0.valuation b ≠ 0 := by
    intro h; rw [h] at hb0; exact absurd hb0 (not_lt.2 zero_le)
  have h1 : W0.valuation (1 + b) = W0.valuation b :=
    Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hb0)
  have hne : (1 + b) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hb0' h1.symm
  refine ⟨(1 + b)⁻¹, M.inv_mem (M.add_mem M.one_mem hbM), ?_, ?_⟩
  · rw [map_inv₀, h1]; exact inv_lt_one_of_one_lt₀ hb0
  · intro W hW
    have hW1 : W.valuation (1 + b) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hbS W hW), map_one]
    have heq : (1 + b)⁻¹ - 1 = -b * (1 + b)⁻¹ := by
      field_simp; ring
    rw [heq, map_mul, map_inv₀, hW1, inv_one, mul_one, Valuation.map_neg]
    exact hbS W hW

end G
end PadicSections
