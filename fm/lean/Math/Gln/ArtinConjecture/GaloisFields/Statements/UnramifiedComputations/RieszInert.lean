import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.RieszHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertDistinctionRiesz
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def RieszLI : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (G : Glob (maximalRealSubfield k) k) (Q : QL G) (m : ℕ)
  (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (σ : LocalCorrespondence.Irr Q.x (m + 1)),
    Q.Test ω Φ → σ.Generic → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.Unit σ → Q.Dist σ → ∃ b : ℂ, Q.IsInertWhittakerValue (nμ Q m) Φ σ b

def InertComponentsDistinguished : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (Tw : Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
  (τ : ArtinGalois.PW.Mem Tw i) (v : (places k).V) (h : ¬ (places k).split v) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
  (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), Tw.N = 2 * n + 1 → IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → (g.Qi v h).Dist σ

def InertDistributionOfRieszDistinction : Prop := RieszLI → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.LocalComponentGenericUnitary → InertComponentsDistinguished → ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.RieszLocalDistributionExistsInert
end ArtinGaloisProofs.InertDistinctionRiesz
