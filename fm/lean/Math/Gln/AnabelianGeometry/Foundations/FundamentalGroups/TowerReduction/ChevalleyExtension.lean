import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas

noncomputable section
namespace PadicSections
namespace G

theorem exists_valuationSubring_comap_algebraMap_eq {F M : Type} [Field F] [Field M] [Algebra F M] (V : ValuationSubring F) :
    ∃ B : ValuationSubring M, B.comap (algebraMap F M) = V := by
  let A0 : LocalSubring M := LocalSubring.map (algebraMap F M) V.toLocalSubring
  obtain ⟨B, hle⟩ := A0.exists_le_valuationSubring
  obtain ⟨h, hloc⟩ := hle
  refine ⟨B, ?_⟩
  symm
  apply valuationSubring_eq_of_le_of_lt_one V (B.comap (algebraMap F M))
  · intro x hx
    exact h ⟨x, hx, rfl⟩
  · intro x hx
    rw [valuation_comap_ringHom_lt_one_iff]
    have hxV := (valuation_lt_one_iff_mem_and_mul_ne_one V x).1 hx
    by_contra hn
    have hxB : algebraMap F M x ∈ B := h ⟨x, hxV.1, rfl⟩
    have h1 : B.valuation (algebraMap F M x) = 1 :=
      le_antisymm ((B.valuation_le_one_iff _).2 hxB) (not_lt.1 hn)
    have hu : IsUnit (⟨algebraMap F M x, hxB⟩ : B) := (B.valuation_eq_one_iff _).2 h1
    have hu' : IsUnit (Subring.inclusion h ⟨algebraMap F M x, ⟨x, hxV.1, rfl⟩⟩) := hu
    obtain ⟨⟨w, hw⟩, hwe⟩ := (hloc.map_nonunit _ hu').exists_right_inv
    obtain ⟨y, hy, hyw⟩ := hw
    apply hxV.2 y hy
    apply (algebraMap F M).injective
    rw [map_mul, map_one, hyw]
    exact congrArg Subtype.val hwe

end G
end PadicSections
