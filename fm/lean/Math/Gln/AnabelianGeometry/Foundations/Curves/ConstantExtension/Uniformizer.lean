import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtensionUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ValuationOfSum

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem valuation_algebraMap_le_iff₂ (x : HPlace k1 F1) (V : HPlace KK F)
    (hV : V.1.comap (algebraMap F1 F) = x.1) (a : F1) {b : F1} (hb : b ≠ 0) :
    V.1.valuation (algebraMap F1 F a) ≤ V.1.valuation (algebraMap F1 F b) ↔
      x.1.valuation a ≤ x.1.valuation b := by
  rw [valuation_algebraMap_le_iff_div_mem x V hV a hb, ← x.1.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]

theorem valuation_algebraMap_lt_one_iff₄ (x : HPlace k1 F1) (V : HPlace KK F)
    (hV : V.1.comap (algebraMap F1 F) = x.1) (a : F1) :
    V.1.valuation (algebraMap F1 F a) < 1 ↔ x.1.valuation a < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have h := valuation_algebraMap_le_iff₂ x V hV 1 ha
  simp only [map_one] at h
  rw [← not_le, ← not_le]
  exact not_congr h

theorem isUnif_algebraMap [IsAlgClosed k1] (hF1 : IsFunField k1 F1)
    (hgen : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤) (x : HPlace k1 F1)
    (V : HPlace KK F) (hV : V.1.comap (algebraMap F1 F) = x.1) {π : F1} (hπ : IsUnif x π) :
    IsUnif V (algebraMap F1 F π) := by
  classical
  refine ⟨valuation_algebraMap_lt_one x V hV hπ.1, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzt : z ∈ IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) := by
    rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hzt
  have hr0 : r ≠ 0 := fun h => hz0 (by simp [h])
  have hq0 : q ≠ 0 := fun h => hz0 (by simp [h])
  obtain ⟨a, ha0, hav⟩ := key_exists_valuation_eq_of_place_above hF1 x hr hr0
  obtain ⟨b, hb0, hbv⟩ := key_exists_valuation_eq_of_place_above hF1 x hq hq0
  have hval : V.1.valuation (r / q) = V.1.valuation (algebraMap F1 F (a / b)) := by
    rw [map_div₀, map_div₀, map_div₀, hav V hV, hbv V hV]
  rw [hval] at hz ⊢
  have h1 := (valuation_algebraMap_lt_one_iff₄ x V hV _).1 hz
  have hπ0 : π ≠ 0 := by
    intro h0
    have := hπ.2 (a / b) h1
    rw [h0, map_zero] at this
    exact (div_ne_zero ha0 hb0) ((Valuation.zero_iff _).1 (le_antisymm this zero_le'))
  exact (valuation_algebraMap_le_iff₂ x V hV _ hπ0).2 (hπ.2 _ h1)

end G
end PadicSections
