import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductUnderLanglands
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.UnramifiedGamma
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor

def SplitFamilyTemperedMember : Prop := ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (h : (places k).split v), v ∈ (W0 T Tw n gc).S →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  (∃ t' ∈ i.2.1, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (hφ : _), Tw.Member i.1 t' ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩) ∧
  ∃ τ₁ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), (rr _ _ τ₁).IsTemperedParameter ∧ ∀ t' ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
    Tw.Member i.1 t' ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ τ₁

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def EpsUnrB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  (∀ i v (c : Cf (base T) r) t, (∀ h, v ∉ (W0 T Tw n gc).S → ∃ y, EpsPartS T gc g n r Tw i M v h c t y) ∧
    ∀ h, ∃ y, EpsPartI T g n r M v h c t y) ∧
  ∀ i v (c : Cf (base T) r), (¬ (places k).split v ∨ v ∉ (W0 T Tw n gc).S) → Continuous (familyEpsilonPart T gc g n r Tw M i v c)
def SplitEpsilonPartsContinuous (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  (∀ i v (c : Cf (base T) r) t, v ∈ (W0 T Tw n gc).S → ∀ h, ∃ y, EpsPartS T gc g n r Tw i M v h c t y) ∧
  ∀ i v (c : Cf (base T) r), (places k).split v → v ∈ (W0 T Tw n gc).S → Continuous (familyEpsilonPart T gc g n r Tw M i v c)
def EpsGlobB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  EpsUnrB T gc g n Tw M r → SplitEpsilonPartsContinuous T gc g n Tw M r →
  ∀ i (c : Cf (base T) r), ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, familyEpsilonPart T gc g n r Tw M i v c t = 1) ∧
    ∀ t, ∏ v ∈ Z, familyEpsilonPart T gc g n r Tw M i v c t = ∏ a, eps Tw i (c.2.1 a) (line M t a)
end body

def EpsUnrC : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EpsUnrB T gc g n Tw M r
def SplitEpsilonPartsContinuousAll : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => SplitEpsilonPartsContinuous T gc g n Tw M r
def EpsGlobC : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EpsGlobB T gc g n Tw M r

def EpsUnr9 : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → EpsUnrC
def EpsOnS9 : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → SplitEpsilonPartsContinuousAll
def EpsGlob9 : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → EpsGlobC
def XEpsProd9b : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → EpsProd9
def XEpsProd9J : Prop := EpsUnr9 → EpsOnS9 → EpsGlob9 → XEpsProd9b
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces
