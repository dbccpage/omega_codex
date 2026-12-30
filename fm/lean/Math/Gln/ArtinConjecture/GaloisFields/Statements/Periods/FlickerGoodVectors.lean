import Gln.ArtinConjecture.GaloisFields.Statements.Periods.FlickerIntegral
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.EulerFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section

namespace ArtinGalois.AutomorphicHeckeAnalysis.FlickerGoodVectorPremises
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation

def RealW : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
    ∀ Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      ∃ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ' ∧ TrK τ φ' ∧ WhittakerFactorsOverFinitePlaces g φ' Wi Wf'

def PeriodNeZero : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    ∃ Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ, InMod2 g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' ∧
      ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v Wf' ≠ 0

def AsFacA : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    AsC (W0 T Tw n gc) 1 π 0 = PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, lAs (base T) v π

def FlickerGoodVectorsOfPeriodNeZero : Prop := RealW → PeriodNeZero → ResPos → ResId → AsFacA → ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral.FlickerGoodVectors

end ArtinGalois.AutomorphicHeckeAnalysis.FlickerGoodVectorPremises
