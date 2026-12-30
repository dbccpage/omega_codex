import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerTower.FixedFields

noncomputable section

namespace PadicSections
namespace G

def separableFixedField {L A : Type} [Field L] [Field A] [Algebra L A]
    (U : Subgroup (A ≃ₐ[L] A)) : IntermediateField L A :=
  IntermediateField.fixedField U ⊓ separableClosure L A

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem mem_sepFix {U : Subgroup (A ≃ₐ[L] A)} {x : A} :
    x ∈ separableFixedField U ↔ (∀ u ∈ U, u x = x) ∧ IsSeparable L x := by
  unfold separableFixedField
  rw [IntermediateField.mem_inf, mem_separableClosure_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun u hu => h1 ⟨u, hu⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun u => h1 u.1 u.2, h2⟩

theorem pow_sep [Algebra.IsAlgebraic L A] (x : A) :
    ∃ n : ℕ, IsSeparable L (x ^ ringExpChar L ^ n) := by
  have : ExpChar (separableClosure L A) (ringExpChar L) :=
    expChar_of_injective_ringHom (algebraMap L (separableClosure L A)).injective _
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure L A) (ringExpChar L) x
  refine ⟨n, ?_⟩
  rw [← mem_separableClosure_iff, ← hy]
  exact y.2

theorem algEquiv_fixes_of_fixes_pow_expChar_pow (σ : A ≃ₐ[L] A) (x : A) (n : ℕ)
    (h : σ (x ^ ringExpChar L ^ n) = x ^ ringExpChar L ^ n) : σ x = x := by
  have : ExpChar A (ringExpChar L) := expChar_of_injective_ringHom (algebraMap L A).injective _
  rw [map_pow] at h
  exact iterateFrobenius_inj A (ringExpChar L) n (by simpa [iterateFrobenius_def] using h)

theorem separableFixedField_le [IsAlgClosed A] [Algebra.IsAlgebraic L A]
    {U : Subgroup (A ≃ₐ[L] A)} (E : IntermediateField L A) (hE : E.fixingSubgroup ≤ U) :
    separableFixedField U ≤ E := by
  intro x hx
  rw [mem_sepFix] at hx
  exact mem_of_isSeparable_of_fixed_by_fixingSubgroup E hx.2 (fun σ hσ => hx.1 σ (hE hσ))

end G
end PadicSections

end
