import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.PlaceStatement
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
set_option autoImplicit false
open NumberField
open DworkFamily.St (Qb)
noncomputable section
namespace ArtinGaloisProofs.WeilGroupDensity

theorem agree (x : LocalCorrespondence.LF) (a b : x.Kb ≃ₐ[x.K] x.Kb) (γ : x.Kb) (h : a γ = b γ) :
    ∀ z ∈ IntermediateField.adjoin x.K ({γ} : Set x.Kb), a z = b z := by
  intro z hz
  have e : (a : x.Kb →ₐ[x.K] x.Kb).comp (IntermediateField.adjoin x.K ({γ} : Set x.Kb)).val =
      (b : x.Kb →ₐ[x.K] x.Kb).comp (IntermediateField.adjoin x.K ({γ} : Set x.Kb)).val :=
    IntermediateField.adjoin_algHom_ext _ fun c hc => by
      obtain rfl : c = γ := hc
      exact h
  exact DFunLike.congr_fun e ⟨z, hz⟩

theorem fix_eq (N : CharactersWithLocalConditions.Fld) (β : Qb) (hβ : β ∈ N) (w d : CharactersWithLocalConditions.G) (h : w⁻¹ * d ∈ CharactersWithLocalConditions.Gal N) :
    d β = w β := by
  have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h β hβ
  have h2 := congrArg w h1
  simpa [AlgEquiv.mul_apply] using h2

end ArtinGaloisProofs.WeilGroupDensity

theorem ArtinGalois.Fam.EmbeddingPlaces.wDense_holds : ArtinGalois.Fam.EmbeddingPlaces.WDense := by
  unfold ArtinGalois.Fam.EmbeddingPlaces.WDense
  intro x α S
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨res, hres, -, -⟩ := LocalCorrespondence.Fin0.dw1 x M.pt M.c M.ι M.pre
  have hfin : FiniteDimensional x.K (IntermediateField.adjoin x.K (S : Set x.Kb)) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  obtain ⟨β, hβ⟩ := LocalCorrespondence.cof x M.ι _ hfin
  have hN : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({β} : Set Qb)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
  obtain ⟨w, hw, hwd⟩ := WeilDeligneTheory.weil.dense M.pt (IntermediateField.adjoin ℚ ({β} : Set Qb)) hN
    (res α : CharactersWithLocalConditions.G) (res α).2
  refine ⟨M.θ.symm ⟨w, hw⟩, fun z hz => ?_⟩
  have h1 : (M.θ.symm ⟨w, hw⟩).1.1 (M.ι β) = α (M.ι β) := by
    rw [← M.eq, MulEquiv.apply_symm_apply, ← hres]
    congr 1
    exact (ArtinGaloisProofs.WeilGroupDensity.fix_eq _ β (IntermediateField.mem_adjoin_simple_self ℚ β) w _ hwd).symm
  have hz' : z ∈ IntermediateField.adjoin x.K ({M.ι β} : Set x.Kb) := by
    rw [← hβ]
    exact IntermediateField.subset_adjoin x.K (S : Set x.Kb) hz
  exact ArtinGaloisProofs.WeilGroupDensity.agree x _ α _ h1 z hz'
