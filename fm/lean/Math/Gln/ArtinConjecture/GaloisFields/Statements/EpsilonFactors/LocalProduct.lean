import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductWithConstant
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductCommonFactor

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def localEpsilonPair (g : GlobalChoices k) (f h : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (s : ℂ) : ℂ :=
  if hh : ∃ e : ℂ, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (φ ψ η : ArtinGalois.Par.Fam k) (Φ : (LocalCorrespondence.lf w).W) (χ : AddChar (LocalCorrespondence.lf w).K Circle),
      ArtinGalois.Par.OfForm r f φ → ArtinGalois.Par.OfForm r h ψ → ArtinGalois.Par.IsTensorFamily₃ φ ψ η → LocalCorrespondence.LF.deg Φ = -1 →
      (∀ y, χ y = g.ψ (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w y)) →
      (η.fin w).eps ε Φ χ s = e then hh.choose else 0
def localEpsilonDesignatedMember (Tw : Tower2 k) (g : GlobalChoices k) (i : Fam Tw) (π : Form k) (w : RamanujanSelberg.Pl k) (u : ℂ) : ℂ :=
  if h : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f then localEpsilonPair g h.choose_spec.2.choose π.out.1 w (1 / 2 + u) else 0

def EpsLocB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  EpsUnrB T gc g n Tw M r → SplitEpsilonPartsContinuous T gc g n Tw M r →
  ∀ i (c : Cf (base T) r) (v : (places k).V) t, familyEpsilonPart T gc g n r Tw M i v c t =
    ∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∏ a, localEpsilonDesignatedMember Tw g i (c.2.1 a) w (line M t a)
def EpsChgB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  ∀ c : Cf (base T) r, ∃ κ : (Fin c.1 → ℝ) → ℂ, (∀ t, κ t ≠ 0) ∧ Continuous κ ∧
    ∀ i, (∃ Z' : Finset (RamanujanSelberg.Pl k), ∀ w ∉ Z', ∀ t, ∏ a, localEpsilonDesignatedMember Tw g i (c.2.1 a) w (line M t a) = 1) ∧
      ∀ t, ∏ᶠ w, ∏ a, localEpsilonDesignatedMember Tw g i (c.2.1 a) w (line M t a) = κ t * ∏ a, eps Tw i (c.2.1 a) (line M t a)
end body

def EpsLocC : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EpsLocB T gc g n Tw M r
def EpsChgC : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EpsChgB T gc g n Tw M r
def EpsLocG : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → EpsLocC
def EpsChgG : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → EpsChgC
def GlobalEpsilonOfLocalProduct : Prop := EpsLocG → EpsChgG → EpsGlob9K
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductOverPlaces
