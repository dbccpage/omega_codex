import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Values

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem frobeniusQuotientIsUnit_holds : FrobeniusQuotientIsUnit := by
  intro p hp ka K _ _ _ _ _ hK ph hph y hy0 u hu x hyx P hP
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨O, hO, hOt, hb⟩ := exists_valuationSubring_comap_eq_and_below_eq x P.1 hP P.2.2
  obtain ⟨hOt', hb'⟩ := comap_galois_ne_top_and_below_eq x ph O hOt hb
  have h1 := hyx O hOt hb
  have h2 := hyx _ hOt' hb'
  have hphy0 : ph y ≠ 0 := by simpa using hy0
  have h3 : O.valuation (ph y) = 1 := by
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hy0] at h2
    rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hphy0]
    refine ⟨h2.1, ?_⟩
    have := h2.2
    change ph y⁻¹ ∈ O at this
    rwa [map_inv₀] at this
  have hq0 : y ^ Nat.card ka ≠ 0 := pow_ne_zero _ hy0
  have hu' : (u : Cl K) = ph y / y ^ Nat.card ka := by rw [← hu, mul_div_cancel_right₀ _ hq0]
  have h4 : O.valuation (u : Cl K) = 1 := by
    rw [hu', map_div₀, h3, map_pow, h1, one_pow, div_one]
  have hu0 : (u : Cl K) ≠ 0 := by
    rw [hu']; exact div_ne_zero hphy0 hq0
  have hu0' : u ≠ 0 := fun h => hu0 (by rw [h]; rfl)
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hu0'] 
  rw [valuation_eq_one_iff_mem_and_inv_mem₁₈ _ hu0] at h4
  refine ⟨?_, ?_⟩
  · rw [← hO]; exact h4.1
  · rw [← hO]
    change ((u⁻¹ : constantExtensionSubfield p K) : Cl K) ∈ O
    simpa using h4.2

end FunctionFieldLFunctionRoots
end G
end PadicSections
