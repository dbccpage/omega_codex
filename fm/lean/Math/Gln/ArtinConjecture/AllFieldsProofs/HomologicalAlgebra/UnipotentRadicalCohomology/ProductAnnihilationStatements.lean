import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.HochschildSerreStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArithmeticGroupCohomology

def RetKill : Prop :=
  ∀ (T T' G G' J : Type) [CommRing T] [CommRing T'] [Group G] [Group G'] (e : G →* G') (A : Rep T' G')
    (B : Rep T G) (i : A.V →+ (J → B.V)) (r : (J → B.V) →+ A.V) (f : T') (t : T) (k : ℕ),
    Function.Bijective e →
    (∀ x, r (i x) = x) →
    (∀ g x, i (A.ρ (e g) x) = fun j => B.ρ g (i x j)) →
    (∀ g y, r (fun j => B.ρ g (y j)) = A.ρ (e g) (r y)) →
    (∀ x, i (f • x) = fun j => t • i x j) →
    (∀ x : groupCohomology B k, t • x = 0) →
    ∀ x : groupCohomology A k, f • x = 0

def QuoRet : Prop :=
  ∀ (T T' 𝒢 𝒢' Γ Γ' δ δ' : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
    [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (K : Subgroup 𝒢)
    (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ) (b : (Level.triv ℂ (K.prod K')).Act T')
    (a : (Level.triv ℂ K).Act T) (q : ℕ),
    (∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) →
    ∃ (J : Type) (i : (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q).V →+ (J → (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W₁) ι).V)) (r : (J → (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W₁) ι).V) →+ (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q).V),
      (∀ x, r (i x) = x) ∧
      (∀ (γ : Γ) x, i ((ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q).ρ (QuotientGroup.mk' (MonoidHom.fst Γ Γ').ker (MonoidHom.inl Γ Γ' γ)) x) = fun j => (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W₁) ι).ρ γ (i x j)) ∧
      (∀ (γ : Γ) y, r (fun j => (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W₁) ι).ρ γ (y j)) = (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q).ρ (QuotientGroup.mk' (MonoidHom.fst Γ Γ').ker (MonoidHom.inl Γ Γ' γ)) (r y)) ∧
      ∀ (f : T') (t : T),
        b.op f - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a.op t) ∈ (Level.triv ℂ (K.prod K')).ideal →
        ∀ x, i (f • x) = fun j => t • i x j

def NKillR : Prop :=
  ∀ (T T' 𝒢 𝒢' Γ Γ' δ δ' : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
    [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (K : Subgroup 𝒢)
    (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ) (b : (Level.triv ℂ (K.prod K')).Act T')
    (a' : (Level.triv ℂ K').Act T) (q : ℕ) (f : T') (t : T),
    (∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) →
    b.op f - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a'.op t) ∈ (Level.triv ℂ (K.prod K')).ideal →
    (∀ x : AutomorphicCohomology.coefficientCohomology a' (AutomorphicCohomology.matRep W₂) ι' q, t • x = 0) →
    ∀ x : groupCohomology (Rep.res (MonoidHom.fst Γ Γ').ker.subtype (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι'))) q,
      f • x = 0

def CutPKillL : Prop := RetKill → QuoRet → PKillL

def CutPKillR : Prop := NKillR → PKillR

end ArtinAllFieldsProofs.P3_11
