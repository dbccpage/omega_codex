import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo
def PeriodLeftTranslationInvariant : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → SysCen → ConjStd →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) φ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
    ∀ h ∈ ConjugationFixedSubgroup g (2 * n + 1), ∀ y, globalPeriod d (rt φ (h * y)) = globalPeriod d (rt φ y)

def Lift : Prop := ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ) (E : Finset (places k).V)
  (y : RamanujanSelberg.G k (2 * n + 1)), IntegralOffPlacesIndicator E y = 1 → ∃ h ∈ ConjugationFixedSubgroup g (2 * n + 1), (∀ w, cI w h = 1) ∧ IntegralOffPlacesIndicator E (h * y) = 1 ∧
    ∀ (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), ∀ v ∈ E,
      locPer g v (shF Wf (h * y)) = locPhi g v Wf (g.act 1 y)


def PerInvB : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → SysCen → ConjStd → SphericalCuspFormTranslate →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∀ c : ArF k (2 * n + 1) → ℂ, (∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ →
    TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf →
    globalPeriod d φ = c Wi * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v Wf) →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) φ →
    WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → ∀ y, IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y = 1 →
    c (shI Wi y) * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPer g v (shF Wf y) =
      c (shI Wi y) * PartialAsaiContinuation (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) 1 π 0 * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locPhi g v Wf (g.act 1 y)
def PeriodInvariantOfFixedGroupIso : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.BaseChangeLemmaOfInputs.FiniteCentralCharacterProperty → PeriodLeftTranslationInvariant
def PeriodLiftClaim : Prop := Lift
def J : Prop := ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.W → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.GeneralLinearAdelicFubini → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.Hilbert90Cutoff → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PhiFac → ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.BarLoc → PeriodLeftTranslationInvariant → Lift → ArtinGalois.AutomorphicHeckeAnalysis.Mz.XLocY
end ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
