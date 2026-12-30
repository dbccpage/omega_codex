import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ProductAnnihilationStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArithmeticGroupCohomology

def OuterProductCohomologyModel : Prop :=
  ∀ (T T' 𝒢 𝒢' Γ Γ' δ δ' : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
    [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (K : Subgroup 𝒢)
    (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ) (b : (Level.triv ℂ (K.prod K')).Act T')
    (a : (Level.triv ℂ K).Act T) (q : ℕ),
    (∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) →
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
      (Φ : (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q).V ≃+ ↥((Level.triv ℂ K).sub (δ → U))),
      (∀ (γ : Γ) x g r, (Φ ((ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q).ρ (QuotientGroup.mk' (MonoidHom.fst Γ Γ').ker (MonoidHom.inl Γ Γ' γ)) x)).1 g r = ∑ c, W₁ γ r c • (Φ x).1 ((ι γ)⁻¹ * g) c) ∧
      ∀ (f : T') (t : T),
        b.op f - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a.op t) ∈ (Level.triv ℂ (K.prod K')).ideal →
        ∀ x, (Φ (f • x)).1 = ArithmeticGroupCohomology.transl (δ → U) (a.op t) (Φ x).1

def CutQuoRet : Prop := OuterProductCohomologyModel → QuoRet

end ArtinAllFieldsProofs.P3_11
