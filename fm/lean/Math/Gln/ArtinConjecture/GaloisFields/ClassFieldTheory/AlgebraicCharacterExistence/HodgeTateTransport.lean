import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Defs

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem htMove : HodgeTateTransport := by
  intro p _ k P j γ ρ M hj
  refine ⟨LarsenPink.Ind.gal hj γ, LarsenPink.res_dec hj γ, fun h i => ?_⟩
  have hr : ∀ δ, res ((γ : Ql p →+* Ql p).comp j) δ = res j (γ⁻¹ * δ * γ) :=
    LarsenPink.res_conj (j := j) (j' := (γ : Ql p →+* Ql p).comp j) (fun _ => rfl)
  rw [h i]
  exact (LarsenPink.finrank_conj γ i (H := localGaloisSubgroup j k P) (ρ := pullbackToLocalGalois j ρ)
    (fun δ => by
      change res _ δ ∈ DecompositionGroupAt P ⊓ Gal k ↔ res j (γ⁻¹ * δ * γ) ∈ DecompositionGroupAt P ⊓ Gal k
      rw [hr])
    (fun δ _ => by
      change ρ (res _ δ) = ρ (res j (γ⁻¹ * δ * γ))
      rw [hr])).symm

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
