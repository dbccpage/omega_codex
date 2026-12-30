import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulEquivarianceStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosQ ArithmeticGroupCohomology

def FnModel : Prop :=
  ∀ (T M ℳ κ δ δ' : Type) [CommRing T] [Algebra ℂ T] [Group M] [Group ℳ] [Fintype κ] [LinearOrder κ] [Fintype δ]
    [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (ι' : M →* ℳ) (K₀ : Subgroup ℳ) (a' : (Level.triv ℂ K₀).Act T)
    (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ) (i : ℕ)
    (W'' : M →* Matrix δ' δ' ℂ) (z : (Finset κ × δ → ℂ) →ₗ[ℂ] (δ' → ℂ)),
    Model U W' i W'' z →
    ∃ ζ : (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').V →ₗ[T] (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W'') ι').V,
      (∀ (F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)) x, (show ArithmeticGroupCohomology.Fn a' (δ' → ℂ) from ζ F).val x = z (F.val x)) ∧
      (∀ G, ∃ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) ∧ ζ F = G) ∧
      (∀ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) → (ζ F = 0 ↔ ∃ H : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), ∀ x, (koszulDifferentialMatrix U).mulVec (H.val x) = F.val x)) ∧
      ∀ m (F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) → ζ ((AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').ρ m F) = (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W'') ι').ρ m (ζ F)

def NCohKos : Prop :=
  ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
    [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ)
    (K : Subgroup 𝒬) (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ)
    (U : (κ → ℝ) → Matrix δ δ ℂ) (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
    (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T) (i : ℕ),
    AutomorphicCohomology.AbPar ι ι' π σ p K W ad u U →
    (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
    (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
    ∃ ψ : (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').V →ₗ[T] (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep π.ker (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W) ι) i).V,
      (∀ y, ∃ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) ∧ ψ F = y) ∧
      (∀ F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) → (ψ F = 0 ↔ ∃ H : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ), ∀ x, (koszulDifferentialMatrix U).mulVec (H.val x) = F.val x)) ∧
      ∀ (q : Q) (F : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)), (∀ x, Deg i (F.val x) ∧ (koszulDifferentialMatrix U).mulVec (F.val x) = 0) →
        ψ ((AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').ρ (π q) F) = (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep π.ker (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W) ι) i).ρ (QuotientGroup.mk' π.ker q) (ψ F)

def CutNKill : Prop := NCohKos → FnModel → QuotientCohomologyAnnihilation

end ArtinAllFieldsProofs.P3_11
