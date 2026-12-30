import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements

namespace PadicSections
namespace K
namespace S3SpecCut

theorem pointExtensionExists_holds : ExtensionExists := by
  intro K N _ _ _ V
  let f := algebraMap K N
  obtain ⟨U, hU⟩ := (LocalSubring.map f V.toLocalSubring).exists_le_valuationSubring
  obtain ⟨h, hloc⟩ := hU
  refine ⟨U, ?_⟩
  ext x
  constructor
  · intro hx
    have hxU : f x ∈ U := hx
    by_contra hxV
    have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.zero_mem
    have hinv : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
    have hmem : f x⁻¹ ∈ (LocalSubring.map f V.toLocalSubring).toSubring :=
      ⟨x⁻¹, hinv, rfl⟩
    have hunit : IsUnit (Subring.inclusion h ⟨f x⁻¹, hmem⟩) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hxU⟩, Subtype.ext ?_⟩
      show f x⁻¹ * f x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨⟨y, hy⟩, hy1⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hunit)
    obtain ⟨v, hv, rfl⟩ := hy
    have hyv : f x⁻¹ * f v = 1 := congrArg Subtype.val hy1
    have : v = x := by
      rw [← map_mul] at hyv
      have h2 : x⁻¹ * v = 1 := f.injective (by rw [hyv, map_one])
      rw [inv_mul_eq_one₀ hx0] at h2
      exact h2.symm
    exact hxV (this ▸ hv)
  · intro hx
    exact h ⟨x, hx, rfl⟩

end S3SpecCut
end K
end PadicSections
