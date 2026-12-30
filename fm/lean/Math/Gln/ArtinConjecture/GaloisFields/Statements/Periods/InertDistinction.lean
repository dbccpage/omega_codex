import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.RieszInert
import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalReplacement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertDistinctionMatching
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def InertDistinctionOfSystemMembers : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : ¬ (places k).split v,
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)),
      IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → (g.Qi v h).Dist σ

def MatchAll : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∃ π : Form k, Match T gc Tw n i τ π

def InertDistinctionOfMatching : Prop := Per2Y → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.GlobalPeriodNonvanishing → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceNonzeroVectors.RepLoc2 → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.TrLoc → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.InertWhittakerModelsAgree →
  MatchAll → InertDistinctionOfSystemMembers

def InertDistributionOfRieszDistinctionSys : Prop := ArtinGaloisProofs.InertDistinctionRiesz.RieszLI → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.LocalComponentGenericUnitary → InertDistinctionOfSystemMembers → ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.RieszLocalDistributionExistsInert
end ArtinGaloisProofs.InertDistinctionMatching
