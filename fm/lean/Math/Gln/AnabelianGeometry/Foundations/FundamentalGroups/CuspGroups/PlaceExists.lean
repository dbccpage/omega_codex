import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem towerPlaceOverExists_holds : TowerPlaceOverExists := by
  intro k L A _ _ _ _ _ l S V
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap L (twT k L A l S)).comp V.1.subtype)
  have hcomap : B.comap (algebraMap L (twT k L A l S)) = V.1 := by
    apply le_antisymm
    · intro x hx
      by_contra hxV
      have hinv : x⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem x).resolve_left hxV
      have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.1.zero_mem
      have hnu : ¬ IsUnit (⟨x⁻¹, hinv⟩ : V.1) := by
        rintro ⟨u, hu⟩
        apply hxV
        have h1 : ((u⁻¹ : V.1ˣ) : V.1) * (u : V.1) = 1 := u.inv_mul
        rw [hu] at h1
        have h2 : (((u⁻¹ : V.1ˣ) : V.1) : L) * x⁻¹ = 1 := congrArg Subtype.val h1
        have h3 : (((u⁻¹ : V.1ˣ) : V.1) : L) = x := by
          field_simp at h2
          exact h2
        rw [← h3]; exact ((u⁻¹ : V.1ˣ) : V.1).2
      apply hnu
      apply hloc.map_nonunit
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap L _ x, hx⟩, ?_⟩
      apply Subtype.ext
      simp [hx0]
    · intro x hx
      exact hB ⟨x, hx⟩
  refine ⟨⟨B, ?_, ?_⟩, hcomap⟩
  · intro h
    apply V.2.2
    rw [← hcomap, h]
    ext x
    simp
  · intro c
    have := V.2.1 c
    rw [← hcomap] at this
    exact this

end G
end PadicSections
