import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.Part04
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ResidueNormStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.ResidueDegree
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Degree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PlaceComapValuation

variable {K : Type} [Field K]

theorem val_one_comap {L : Type} [Field L] (i : L →+* HE.Cl K) (w : ValuationSubring (HE.Cl K))
    (c : L) (h : (w.comap i).valuation c = 1) : w.valuation (i c) = 1 := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at h
  have h1 : c ∈ w.comap i := ((w.comap i).valuation_le_one_iff _).1 h.le
  have h2 : c⁻¹ ∈ w.comap i := by
    apply ((w.comap i).valuation_le_one_iff _).1
    rw [map_inv₀, h, inv_one]
  have h1' : w.valuation (i c) ≤ 1 := (w.valuation_le_one_iff _).2 h1
  have h2' : w.valuation (i c⁻¹) ≤ 1 := (w.valuation_le_one_iff _).2 h2
  have hm : w.valuation (i c) * w.valuation (i c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
  by_contra hne
  have hlt : w.valuation (i c) < 1 := lt_of_le_of_ne h1' hne
  have : w.valuation (i c) * w.valuation (i c⁻¹) ≤ w.valuation (i c) * 1 :=
    by gcongr
  rw [hm, mul_one] at this
  exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)

theorem comap_place {ka' L : Type} [Field ka'] [Finite ka'] [Field L] [Algebra ka' L]
    (i : L →+* HE.Cl K) (w : ValuationSubring (HE.Cl K)) (c : ka') : algebraMap ka' L c ∈ w.comap i := by
  have : Fintype ka' := Fintype.ofFinite ka'
  have hn : 2 ≤ Fintype.card ka' := Fintype.one_lt_card
  apply InertiaConjugationOpen.val_le_one_of_pow _ _ (Fintype.card ka') hn
  rw [← map_pow, FiniteField.pow_card]

end PlaceComapValuation
end G
end PadicSections
