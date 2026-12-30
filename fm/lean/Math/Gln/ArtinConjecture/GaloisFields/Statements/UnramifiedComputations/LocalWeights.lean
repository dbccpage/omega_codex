import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.EulerFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation

def LBd : Prop := ArtinGalois.PW.PlAx → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π → ∀ v ∉ (W0 T Tw n gc).S,
    (∃ r : ℝ, C⁻¹ ≤ r ∧ r ≤ C ∧ lAs (base T) v π = r) ∧ C⁻¹ ≤ ‖localRankinSelbergLAtOne (base T) v π‖ ∧ ‖localRankinSelbergLAtOne (base T) v π‖ ≤ C

def SplitLocalWeightFormula : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ (a : (places k).V → ℂ) (C : ℝ), 0 < C ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, (places k).split v →
      ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ weightAtPlace T Tw n gc g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ v = a v * ρ

def WtIn : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ (a : (places k).V → ℂ) (C : ℝ), 0 < C ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S,
      ¬ (places k).split v → ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧
        weightAtPlace T Tw n gc g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ v = a v * ρ * lAs (base T) v π

def LocalWeightOfSplitInert : Prop := LBd → SplitLocalWeightFormula → WtIn → XWt
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights
