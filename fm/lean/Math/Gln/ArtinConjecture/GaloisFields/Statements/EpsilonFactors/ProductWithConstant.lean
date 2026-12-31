import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductPieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def GlobalEpsilonCommonFactor (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  EpsUnrB T gc g n Tw M r → SplitEpsilonPartsContinuous T gc g n Tw M r →
  ∀ c : Cf (base T) r, ∃ κ : (Fin c.1 → ℝ) → ℂ, (∀ t, κ t ≠ 0) ∧ Continuous κ ∧
    ∀ i, ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, familyEpsilonPart T gc g n r Tw M i v c t = 1) ∧
      ∀ t, ∏ v ∈ Z, familyEpsilonPart T gc g n r Tw M i v c t = κ t * ∏ a, eps Tw i (c.2.1 a) (line M t a)
def EpsilonProductWithFactor (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  (∀ i v (c : Cf (base T) r) t, (∀ h, ∃ y, EpsPartS T gc g n r Tw i M v h c t y) ∧ ∀ h, ∃ y, EpsPartI T g n r M v h c t y) ∧
  (∀ i v (c : Cf (base T) r), Continuous (familyEpsilonPart T gc g n r Tw M i v c)) ∧
  ∀ c : Cf (base T) r, ∃ κ : (Fin c.1 → ℝ) → ℂ, (∀ t, κ t ≠ 0) ∧ Continuous κ ∧
    ∀ i, ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, familyEpsilonPart T gc g n r Tw M i v c t = 1) ∧
      ∀ t, ∏ v ∈ Z, familyEpsilonPart T gc g n r Tw M i v c t = κ t * ∏ a, eps Tw i (c.2.1 a) (line M t a)
end body

def GlobalEpsilonCommonFactorAll : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => GlobalEpsilonCommonFactor T gc g n Tw M r
def EpsProd9K : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EpsilonProductWithFactor T gc g n Tw M r
def EpsGlob9K : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → GlobalEpsilonCommonFactorAll
def EpsilonProductWithFactorOfPieces : Prop :=
  EpsUnr9 → EpsOnS9 → EpsGlob9K → (LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → EpsProd9K)
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor
