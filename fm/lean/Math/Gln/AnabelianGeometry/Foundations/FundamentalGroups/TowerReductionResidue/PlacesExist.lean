import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ReducedPlaceSet
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.PlaceOverGraph
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.PlaceOverConstantPoint
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.IndependencePreserved
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.TranscendentalShift
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B

theorem constant_and_generic_places_exist : ConstantGenericPlacesExist := by
  intro k L A F _ _ _ _ _ _ _ _ _ _ hB
  have : IsAlgClosed k := hB.1
  have hκ : ∀ c : k, (algebraMap A F) (algebraMap k A c) = (algebraMap L F) (algebraMap k L c) :=
    hB.2.2.2.2.1
  have hD : ∀ (m : ℕ) (e : Fin m → A), LinearIndependent k e → ∀ z : Fin m → L,
      ∑ j, (algebraMap A F) (e j) * (algebraMap L F) (z j) = 0 → ∀ j, z j = 0 :=
    fun m e he z h0 => coeff_eq_zero_of_sum_algebraMap_mul_eq_zero hB e he z h0
  refine ⟨fun V => ?_, ?_⟩
  · obtain ⟨B, hBA, hBV⟩ := exists_valuationSubring_const_mem_comap_eq (α := algebraMap A F) (io := algebraMap L F)
      (κ := algebraMap k L) (V := V.1) hκ (fun c => V.2.1 c) hD
      (fun v hv => PadicSections.V.CPDeg1_value hB.2.1 V hv)
    have hne : B ≠ ⊤ := by
      rintro rfl
      apply V.2.2
      rw [← hBV]
      rfl
    exact ⟨⟨B, hBA, hne⟩, hBV⟩
  · have hxi : ∀ c : k, (algebraMap L A) (algebraMap k L c) = algebraMap k A c := fun c =>
      (IsScalarTower.algebraMap_apply k L A c).symm
    obtain ⟨B, hBA, hBy⟩ := exists_valuationSubring_sub_lt_one (α := algebraMap A F) (io := algebraMap L F)
      (xi := algebraMap L A) (algebraMap k L) hκ hxi hD
    have hne : B ≠ ⊤ := by
      rintro rfl
      obtain ⟨x0, hx0, -⟩ := hB.2.1.2.1
      have h := hBy x0
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h
      rcases h with h | h
      · have := eval_sub_const_ne_zero_of_transcendental hB hx0 (algebraMap L A x0) Polynomial.X Polynomial.X_ne_zero
        rw [Polynomial.eval₂_X] at this
        exact this h
      · exact h (ValuationSubring.mem_top _)
    exact ⟨⟨B, hBA, hne⟩, hBy⟩

end G
end PadicSections
