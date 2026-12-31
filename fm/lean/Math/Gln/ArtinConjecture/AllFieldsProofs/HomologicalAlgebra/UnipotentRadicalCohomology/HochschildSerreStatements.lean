import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArithmeticGroupCohomology

def HochschildSerreProduct : Prop :=
  ∀ (T Γ : Type) [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] (M : Rep T Γ) (n : ℕ) (f : ℕ → T),
    (∀ i ≤ n, ∀ x : groupCohomology (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep N M i) (n - i), f i • x = 0) →
    ∀ x : groupCohomology M n, (∏ i ∈ Finset.range (n + 1), f i) • x = 0

def PKillL : Prop :=
  ∀ (T T' 𝒢 𝒢' Γ Γ' δ δ' : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
    [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (K : Subgroup 𝒢)
    (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ) (b : (Level.triv ℂ (K.prod K')).Act T')
    (a : (Level.triv ℂ K).Act T) (p q : ℕ) (f : T') (t : T),
    (∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) →
    b.op f - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a.op t) ∈ (Level.triv ℂ (K.prod K')).ideal →
    (∀ x : AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep W₁) ι p, t • x = 0) →
    ∀ x : groupCohomology (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q) p,
      f • x = 0

def PKillR : Prop :=
  ∀ (T T' 𝒢 𝒢' Γ Γ' δ δ' : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
    [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (K : Subgroup 𝒢)
    (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ) (b : (Level.triv ℂ (K.prod K')).Act T')
    (a' : (Level.triv ℂ K').Act T) (p q : ℕ) (f : T') (t : T),
    (∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) →
    b.op f - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a'.op t) ∈ (Level.triv ℂ (K.prod K')).ideal →
    (∀ x : AutomorphicCohomology.coefficientCohomology a' (AutomorphicCohomology.matRep W₂) ι' q, t • x = 0) →
    ∀ x : groupCohomology (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q) p,
      f • x = 0

end ArtinAllFieldsProofs.P3_11
