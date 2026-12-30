import Mathlib

namespace PadicSections
namespace G

theorem surjective_of_fixed_only_by_one_via_galois {K E R : Type} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    [CommRing R] (φ : R →+* E) (hK : ∀ x : K, ∃ r, φ r = algebraMap K E x)
    (hinv : ∀ r, φ r ≠ 0 → ∃ r', φ r' = (φ r)⁻¹)
    (hfix : ∀ τ : E ≃ₐ[K] E, (∀ r, τ (φ r) = φ r) → τ = 1) : ∀ z : E, ∃ r, φ r = z := by
  let M : Subalgebra K E :=
    { φ.range with
      algebraMap_mem' := fun x => by
        obtain ⟨r, hr⟩ := hK x
        exact ⟨r, hr⟩ }
  have hMinv : ∀ x ∈ M, x⁻¹ ∈ M := by
    rintro x ⟨r, rfl⟩
    by_cases h0 : φ r = 0
    · rw [h0, inv_zero]; exact M.zero_mem
    · obtain ⟨r', hr'⟩ := hinv r h0
      exact ⟨r', hr'⟩
  let F : IntermediateField K E := M.toIntermediateField hMinv
  have hfs : F.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro τ hτ
    rw [Subgroup.mem_bot]
    apply hfix τ
    intro r
    exact hτ ⟨φ r, ⟨r, rfl⟩⟩
  have hF : F = ⊤ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, hfs]
    exact IntermediateField.fixedField_bot
  intro z
  have hz : z ∈ F := by rw [hF]; exact IntermediateField.mem_top
  exact hz

end G
end PadicSections
