import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_valuationSubring_extension₂ {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (B : ValuationSubring K) : ∃ A : ValuationSubring L, A.comap f = B := by
  obtain ⟨A, hle, hloc⟩ := (LocalSubring.map f B.toLocalSubring).exists_le_valuationSubring
  refine ⟨A, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxB
    have hx0 : x ≠ 0 := by rintro rfl; exact hxB B.zero_mem
    have hinv : x⁻¹ ∈ B := (B.mem_or_inv_mem x).resolve_left hxB
    have hmem : f x⁻¹ ∈ (LocalSubring.map f B.toLocalSubring).toSubring :=
      by rw [LocalSubring.map_toSubring]; exact Subring.mem_map.2 ⟨x⁻¹, hinv, rfl⟩
    set a : (LocalSubring.map f B.toLocalSubring).toSubring := ⟨f x⁻¹, hmem⟩
    have hfx0 : f x ≠ 0 := by simpa using hx0
    have hunit : IsUnit (Subring.inclusion hle a) := by
      refine IsUnit.of_mul_eq_one (⟨f x, hx⟩ : A.toSubring) ?_
      apply Subtype.ext
      show f x⁻¹ * f x = 1
      rw [map_inv₀, inv_mul_cancel₀ hfx0]
    have hua : IsUnit a := hloc.map_nonunit a hunit
    obtain ⟨u, hu⟩ := hua
    have h1 : ((u⁻¹ : (LocalSubring.map f B.toLocalSubring).toSubring ˣ) : L) * f x⁻¹ = 1 := by
      have := congrArg (fun z : (LocalSubring.map f B.toLocalSubring).toSubring => (z : L))
        (Units.inv_mul u)
      simpa [hu, a] using this
    have h2 : ((u⁻¹ : (LocalSubring.map f B.toLocalSubring).toSubring ˣ) : L) = f x := by
      rw [map_inv₀] at h1
      field_simp at h1
      exact h1
    have h3 : f x ∈ (LocalSubring.map f B.toLocalSubring).toSubring := by
      rw [← h2]; exact Subtype.property (u⁻¹ : (LocalSubring.map f B.toLocalSubring).toSubring ˣ).val
    rw [LocalSubring.map_toSubring] at h3
    obtain ⟨b, hb, hbx⟩ := Subring.mem_map.1 h3
    exact hxB (f.injective hbx ▸ hb)
  · intro hx
    exact hle (by rw [LocalSubring.map_toSubring]; exact Subring.mem_map.2 ⟨x, hx, rfl⟩)

end G
end PadicSections
