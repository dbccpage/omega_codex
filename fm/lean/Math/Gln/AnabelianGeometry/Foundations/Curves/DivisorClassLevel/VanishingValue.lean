import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.ReductionOfConstants

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F]
  [Algebra L F] {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}

omit [Algebra k κ] in
theorem valuation_algebraMap_uniformizer_lt_one₂ {y : B.HPlace k L} {π : L} (hπ : B.IsUnif y π) {x : B.HPlace κ F}
    (hup : x.1.comap (algebraMap L F) = y.1) : x.1.valuation (algebraMap L F π) < 1 := by
  have hmem : algebraMap L F π ∈ x.1 := by
    have : π ∈ y.1 := (y.1.valuation_le_one_iff _).1 hπ.1.le
    rw [← hup] at this; exact this
  have hπ0 : π ≠ 0 := fun h => B.Voc_unif_ne_zero y hπ (by simp [h])
  by_contra hc
  push Not at hc
  have h1 : x.1.valuation (algebraMap L F π) = 1 := le_antisymm ((x.1.valuation_le_one_iff _).2 hmem) hc
  have h2 : (algebraMap L F π)⁻¹ ∈ x.1 := by
    rw [← x.1.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [← map_inv₀] at h2
  have h3 : π⁻¹ ∈ y.1 := by rw [← hup]; exact h2
  have h4 := (y.1.valuation_le_one_iff _).2 h3
  rw [map_inv₀] at h4
  have hpos : 0 < y.1.valuation π := zero_lt_iff.2 (B.Voc_unif_ne_zero y hπ)
  exact absurd hπ.1 (not_lt.2 ((inv_le_one₀ hpos).1 h4))

theorem reductionValue_mem (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {y : B.HPlace k L} {π : L} (hπ : B.IsUnif y π)
    {x : B.HPlace κ F} (hx : rp x = y) : algebraMap L F π ∈ x.1 := by
  have : π ∈ (rp x).1 := by rw [hx]; exact (y.1.valuation_le_one_iff _).1 hπ.1.le
  exact (hR.2.2.2.2.1 x π this).1

theorem vl_zero_of_reduction [IsAlgClosed κ] (hF : B.IsFunField κ F) (hR : IsConstantReduction (k := k) (L := L) w u rd rp)
    {y : B.HPlace k L} {π : L} (hπ : B.IsUnif y π) {x : B.HPlace κ F} (hx : rp x = y) :
    x.1.valuation (algebraMap L F π - algebraMap κ F (vl x (algebraMap L F π))) < 1 := by
  have hex := PlaceValueExistence.exists_valuation_sub_lt_one_of_deg_one x (place_deg_eq_one_of_isAlgClosed₃ hF x) (algebraMap L F π) (reductionValue_mem hR hπ hx)
  exact Classical.epsilon_spec hex

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
