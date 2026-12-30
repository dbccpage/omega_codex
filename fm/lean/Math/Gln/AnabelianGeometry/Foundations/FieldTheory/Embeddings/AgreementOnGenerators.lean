import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.AgreementOnGenerators

theorem wd {k Ω E : Type} [Field k] [Field Ω] [Field E] [Algebra k Ω] [Algebra k E]
    (ι : E →ₐ[k] Ω) (σ σ' : Ω ≃+* Ω) (S : Set Ω)
    (hgen : IntermediateField.adjoin k S = ι.fieldRange)
    (hk : ∀ c : k, σ (algebraMap k Ω c) = σ' (algebraMap k Ω c)) (hS : ∀ x ∈ S, σ x = σ' x) :
    ∀ x : E, σ (ι x) = σ' (ι x) := by
  have hle : (IntermediateField.adjoin k S).toSubfield ≤
      RingHom.eqLocusField σ.toRingHom σ'.toRingHom := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro x (⟨c, rfl⟩ | hx)
    · exact hk c
    · exact hS x hx
  intro x
  have hx : ι x ∈ (IntermediateField.adjoin k S).toSubfield := by
    show ι x ∈ IntermediateField.adjoin k S
    rw [hgen]; exact ⟨x, rfl⟩
  exact hle hx

end PadicSections.G.AgreementOnGenerators
