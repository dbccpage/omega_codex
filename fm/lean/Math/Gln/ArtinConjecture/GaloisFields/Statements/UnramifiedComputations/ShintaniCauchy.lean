import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaIntegralInputs

def ShintaniCasselmanShalika : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (σ : LocalCorrespondence.Irr x (m + 1)) (v₀ : σ.V) (α : Multiset ℂ),
  σ.Generic → v₀ ≠ 0 → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v₀ α → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.UnrChar x D.ψ →
  ∃ W ∈ σ.Wh D.ψ, W 1 = 1 ∧ (∀ g, ∀ k ∈ RamanujanSelberg.KO x.v (m + 1), W (g * k) = W g) ∧
    ∀ β : Fin (m + 1) → ℂ, Finset.univ.val.map β = α → ∀ l : Fin (m + 1) → ℤ,
      LocalCorrespondence.ev W (diagonal fun i => ((D.ϖ ^ l i : x.Kˣ) : x.K)) =
        if Antitone l then ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.borelModulusSqrt x l * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur l β else 0

def UBd : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (v₀ : σ.V) (α : Multiset ℂ),
  σ.Generic → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.Unit σ → v₀ ≠ 0 → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v₀ α → ∀ a ∈ α, ‖a‖ ^ 2 < (x.q : ℝ)

def CauchyTr : Prop := ∀ (m : ℕ) (x y : Fin (m + 1) → ℂ), (∀ i j, ‖x i * y j‖ < 1) →
  HasSum (fun l : {l : Fin (m + 1) → ℕ // Antitone l ∧ l (Fin.last m) = 0} =>
      ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l.1 i : ℤ)) x * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.schur (fun i => (l.1 i : ℤ)) y)
    ((1 - (∏ i, x i) * ∏ i, y i) * ∏ i, ∏ j, (1 - x i * y j)⁻¹)

def CasselmanShalikaIntegralOfInputs : Prop := ShintaniCasselmanShalika → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.SphericalIwasawaIntegrationFormula → CauchyTr → UBd → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.CasselmanShalikaCauchyIdentity
end ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaIntegralInputs
