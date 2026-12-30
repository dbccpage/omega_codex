import Mathlib

namespace PadicSections
namespace G

theorem exists_valuationSubring_comap_eq₁₁ {M B : Type} [Field M] [Field B] (f : M →+* B)
    (Y : ValuationSubring M) : ∃ y : ValuationSubring B, y.comap f = Y := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp Y.subtype)
  refine ⟨A, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hxY
    have hxi : x⁻¹ ∈ Y := (Y.mem_or_inv_mem x).resolve_left hxY
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hxY Y.zero_mem
    have hu : IsUnit ((f.comp Y.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hxi⟩) := by
      refine IsUnit.of_mul_eq_one (⟨f x, hx⟩ : A.toSubring) ?_
      apply Subtype.ext
      simp [hx0]
    have hu' : IsUnit (⟨x⁻¹, hxi⟩ : Y) := hloc.1 _ hu
    obtain ⟨v, hv⟩ := hu'
    have : x ∈ Y := by
      have h1 : ((v⁻¹ : Yˣ) : Y) * (⟨x⁻¹, hxi⟩ : Y) = 1 := by rw [← hv]; simp
      have h2 : (((v⁻¹ : Yˣ) : Y) : M) = x := by
        have := congrArg (fun t : Y => (t : M)) h1
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
        field_simp at this
        exact this
      rw [← h2]; exact (((v⁻¹ : Yˣ) : Y)).2
    exact hxY this
  · intro hx
    exact hA ⟨x, hx⟩

end G
end PadicSections
