import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArithmeticGroupCohomology

def GradedProductAnnihilation : Prop :=
  ∀ (T T' 𝒢 𝒢' Γ Γ' δ δ' : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
    [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (K : Subgroup 𝒢)
    (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ) (b : (Level.triv ℂ (K.prod K')).Act T')
    (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ K').Act T) (n : ℕ) (f : ℕ → T'),
    (∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) →
    (∀ p ≤ n,
      (∃ t, b.op (f p) - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a.op t) ∈ (Level.triv ℂ (K.prod K')).ideal ∧
        ∀ x : AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep W₁) ι p, t • x = 0) ∨
      (∃ t, b.op (f p) - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a'.op t) ∈ (Level.triv ℂ (K.prod K')).ideal ∧
        ∀ x : AutomorphicCohomology.coefficientCohomology a' (AutomorphicCohomology.matRep W₂) ι' (n - p), t • x = 0)) →
    ∀ x : AutomorphicCohomology.coefficientCohomology b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι') n, (∏ p ∈ Finset.range (n + 1), f p) • x = 0

end ArtinAllFieldsProofs.P3_11
