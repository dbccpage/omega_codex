import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalInvarianceHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.NonzeroPeriodVector
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor ArtinGalois.AutomorphicHeckeAnalysis.Lo

def ExistsVectorPeriodNeZero : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
      (∃ φ, IsVectorOfMember τ φ ∧ IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ ∧ globalPeriod d φ ≠ 0) ∧
      ∀ φ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ → IntegrableOn φ (d.DF ∩ determinantSlab₂) d.μF

def GlobalPeriodNeZeroOfVector : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Mz.TensorY → ExistsVectorPeriodNeZero → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.GlobalPeriodNonvanishing

end ArtinGalois.AutomorphicHeckeAnalysis.NonzeroPeriodVector
