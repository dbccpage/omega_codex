import Mathlib

noncomputable section

namespace PadicSections
namespace G

def Nf0DfGal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (τ : L ≃ₐ[K] L),
    IsCyclic (L ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers τ)] L) ∧
    orderOf τ = Module.finrank (IntermediateField.fixedField (Subgroup.zpowers τ)) L ∧
    ∀ σ : L ≃ₐ[K] L, (∀ x ∈ IntermediateField.fixedField (Subgroup.zpowers τ), σ x = x) →
      σ ∈ Subgroup.zpowers τ

end G
end PadicSections
