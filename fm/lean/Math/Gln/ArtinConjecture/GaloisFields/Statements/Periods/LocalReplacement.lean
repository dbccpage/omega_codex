import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalInvarianceHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceNonzeroVectors
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.Lo ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises

def RepLoc2 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) (E₀ : Finset (places k).V)
  {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi : ArF k (2 * n + 1))
  (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (v : (places k).V) (h : ¬ (places k).split v)
  (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)) (W' : (g.Qi v h).x.G (2 * n + 1) → ℂ),
  v ∈ E₀ → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff E₀ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod2 g E₀ τ Wf → φ ≠ 0 → IsFormOfMember τ φ₀ → ArtinGalois.Aut.Loc (g.Qi v h).w φ₀ σ →
    W' ∈ σ.Wh (g.Qi v h).Dx.ψ → ∃ φ', IsVectorOfMember τ φ' ∧ IsKFiniteUnramifiedOff E₀ φ' ∧ WhittakerFactorsOverFinitePlaces g φ' Wi (Function.update Wf (g.Qi v h).w W')

def PerInvV3 : Prop := Per2Y → GlobalPeriodNonvanishing → RepLoc2 → TrLoc → InertWhittakerModelsAgree → ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.PerInvV
end ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceNonzeroVectors
