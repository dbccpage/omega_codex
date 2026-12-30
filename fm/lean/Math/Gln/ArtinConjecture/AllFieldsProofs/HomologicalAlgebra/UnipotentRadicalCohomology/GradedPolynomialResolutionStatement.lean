import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulComplexDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosQ ArithmeticGroupCohomology

def PolResG : Prop :=
  ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
    [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ)
    (K : Subgroup 𝒬) (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ)
    (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
    (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T) (t : T) (n : ℕ),
    AutomorphicCohomology.AbPar ι ι' π σ p K W ad u U →
    (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
    (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
    (∀ i b, i + b = n → ∃ (δ' : Type) (_ : Fintype δ') (_ : DecidableEq δ') (W'' : M →* Matrix δ' δ' ℂ)
      (z : (Finset κ × δ → ℂ) →ₗ[ℂ] (δ' → ℂ)), Model U W' i W'' z ∧
        ∀ x : AutomorphicCohomology.coefficientCohomology a' (AutomorphicCohomology.matRep W'') ι' b, t • x = 0) →
    ∀ x : AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep W) ι n, t ^ (n + 1) • x = 0

end ArtinAllFieldsProofs.P3_11
