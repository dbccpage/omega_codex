import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ExplicitComparisonMap
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CoefficientRepMembership
open DworkFamily.St (Ql)
open ArtinGalois.Fam

lemma coefficient_rep_mem_subspace {B : Base} {D : Datum B} {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (g : PadicGeneralLinearProduct D) :
    ∀ x ∈ WeylModuleTensorSpan W, WeylModulePadicRepresentation W g x ∈ WeylModuleTensorSpan W := by
  intro x hx
  have h : WeylModuleTensorSpan W ≤ (WeylModuleTensorSpan W).comap (WeylModulePadicRepresentation W g) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    show WeylModulePadicRepresentation W g (PiTensorProduct.tprod (Ql B.p) f) ∈ WeylModuleTensorSpan W
    refine Submodule.subset_span ⟨fun i => (W i.tau).ξ (embeddingFactorHom D i g) (f i),
      fun i => (W i.tau).stab (embeddingFactorHom D i g) (f i) (hf i), ?_⟩
    simp only [WeylModulePadicRepresentation, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod]
    rfl
  exact h hx

end ArtinGaloisProofs.CoefficientRepMembership

theorem ArtinGalois.Fam.vSStab_holds : ArtinGalois.Fam.CoefficientModuleStable := by
  unfold ArtinGalois.Fam.CoefficientModuleStable
  intro B D lam W γ x hx
  exact ArtinGaloisProofs.CoefficientRepMembership.coefficient_rep_mem_subspace W (ArtinGalois.Fam.diagonalPadicEmbedding D γ) x hx
