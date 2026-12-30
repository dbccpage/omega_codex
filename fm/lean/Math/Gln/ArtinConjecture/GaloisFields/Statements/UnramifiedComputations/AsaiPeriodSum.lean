import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertEigenvalues
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

def InertUnif : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QL G), RamanujanSelberg.Unif Q.x.v (Units.map (Q.e.f : Q.y.K →* Q.x.K) Q.Dy.ϖ)

def PerSum : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QL G) (m : ℕ) (t : Q.x.G (m + 1)), RamanujanSelberg.Unif Q.x.v (Units.map (Q.e.f : Q.y.K →* Q.x.K) Q.Dy.ϖ) → t.val.IsDiag →
  ∃ c : ℂ, ∀ α : Fin (m + 1) → ℂ, ∏ i, α i = 1 → ∀ W : Q.x.G (m + 1) → ℂ,
    (∀ (a u : Q.x.G (m + 1)), (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : Q.x.G (m + 1)).val i j‖ ≤ 1) →
      W (a * u) = W a) →
    (∀ l : Fin (m + 1) → ℤ, W (t * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal Q.x (Units.map (Q.e.f : Q.y.K →* Q.x.K) Q.Dy.ϖ) l) =
      if Antitone l then (Real.sqrt Q.x.q : ℂ) ^ (-(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * l i)) *
        ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight l α else 0) →
    Q.per W = c * ∑' b : {b : Fin m → ℕ // Antitone b},
      (Q.y.q : ℂ) ^ (-(∑ i, (b.1 i : ℤ))) * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1) α

def WeightedLittlewoodIdentity : Prop := ∀ (m : ℕ) (α : Fin (m + 1) → ℂ) (q : ℝ), 1 < q → (∀ i, ‖α i‖ ≤ 1) →
  HasSum (fun b : {b : Fin m → ℕ // Antitone b} =>
      (q : ℂ) ^ (-(∑ i, (b.1 i : ℤ))) * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1) α)
    ((1 - (∏ i, α i) / (q : ℂ) ^ (m + 1)) * (∏ i, (1 - α i / (q : ℂ))⁻¹) *
      ∏ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}, (1 - α p.1.1 * α p.1.2 / (q : ℂ) ^ 2)⁻¹)

def I2K : Prop := ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.ShintaniFormulaHeckeEigenfunction → ArtinGalois.AutomorphicHeckeAnalysis.InertEigenvalueMatching.LinkU2 → PerSum → InertUnif → WeightedLittlewoodIdentity → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.AsEuler →
  ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I2
end ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum
