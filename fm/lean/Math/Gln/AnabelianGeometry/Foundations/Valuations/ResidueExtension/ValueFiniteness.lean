import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mul_mem_iff_mem_of_valuation_eq_one {L : Type} [Field L] (W : ValuationSubring L) (t y : L)
    (hy : W.valuation y = 1) : t * y ∈ W ↔ t ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_mul, hy, mul_one]

theorem exists_content_normalize_coeff_valuation_one {k : Type} [Field k] (O : ValuationSubring k) (P : k[X]) (hP : P ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ (∀ i, (C c⁻¹ * P).coeff i ∈ O) ∧
      ∃ i, O.valuation ((C c⁻¹ * P).coeff i) = 1 := by
  classical
  obtain ⟨i, hi, hmax⟩ := P.support.exists_max_image (fun j => O.valuation (P.coeff j))
    (Polynomial.support_nonempty.2 hP)
  have hc : P.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have hpos : O.valuation (P.coeff i) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  refine ⟨P.coeff i, hc, fun j => ?_, i, ?_⟩
  · rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hj : j ∈ P.support
    · calc (O.valuation (P.coeff i))⁻¹ * O.valuation (P.coeff j)
          ≤ (O.valuation (P.coeff i))⁻¹ * O.valuation (P.coeff i) := by gcongr; exact hmax j hj
        _ = 1 := inv_mul_cancel₀ hpos
    · have h0 : P.coeff j = 0 := by simpa [Polynomial.mem_support_iff] using hj
      rw [h0]; simp
  · rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_cancel₀ hpos]

theorem mem_of_mem_of_gauss_of_mem_adjoin {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (z : L) (W₁ W₂ : ValuationSubring L) (h₁ : GrdGauss O z W₁) (h₂ : GrdGauss O z W₂)
    (x : L) (hx : x ∈ IntermediateField.adjoin k₁ ({z} : Set L)) : x ∈ W₁ → x ∈ W₂ := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k₁ x).1 hx
  intro hx1
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : aeval z s = 0
  · simp [hs]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨c, hc, hc1, hc2⟩ := exists_content_normalize_coeff_valuation_one O r hr
  obtain ⟨d, hd, hd1, hd2⟩ := exists_content_normalize_coeff_valuation_one O s hs0
  have key : ∀ W : ValuationSubring L, GrdGauss O z W →
      (aeval z r / aeval z s ∈ W ↔ c / d ∈ O) := by
    intro W hW
    have ur := hW.2 _ hc1 hc2
    have us := hW.2 _ hd1 hd2
    have ha : algebraMap k₁ L c ≠ 0 := (_root_.map_ne_zero _).2 hc
    have hb : algebraMap k₁ L d ≠ 0 := (_root_.map_ne_zero _).2 hd
    have e : aeval z r / aeval z s = algebraMap k₁ L (c / d) *
        (aeval z (C c⁻¹ * r) / aeval z (C d⁻¹ * s)) := by
      simp only [map_mul, aeval_C, map_div₀, map_inv₀]
      field_simp
    rw [e, mul_mem_iff_mem_of_valuation_eq_one W _ _ (by rw [map_div₀, ur, us, div_one]), ← hW.1,
      ValuationSubring.mem_comap]
  exact (key W₂ h₂).2 ((key W₁ h₁).1 hx1)

theorem GrdVFin_holds : GaussValuationExtensionsFinite := by
  intro k₁ L _ _ _ p O z hS
  have := KummerReductionSourceData.finiteDimensional_adjoin_of_isSeparable₂ hS.2.2.2.2.1 z hS.2.2.2.2.2.2
  rcases Set.eq_empty_or_nonempty {W : ValuationSubring L | GrdGauss O z W} with h | ⟨W₀, hW₀⟩
  · rw [h]; exact Set.finite_empty
  refine (KummerReductionSourceData.finiteValuationsAbove_proof (IntermediateField.adjoin k₁ ({z} : Set L)) L inferInstance
      (W₀.comap (algebraMap _ L))).subset ?_
  intro W hW
  show W.comap _ = W₀.comap _
  ext x
  simp only [ValuationSubring.mem_comap]
  exact ⟨fun h => mem_of_mem_of_gauss_of_mem_adjoin O z W W₀ hW hW₀ _ x.2 h,
    fun h => mem_of_mem_of_gauss_of_mem_adjoin O z W₀ W hW₀ hW _ x.2 h⟩

end G
end PadicSections
