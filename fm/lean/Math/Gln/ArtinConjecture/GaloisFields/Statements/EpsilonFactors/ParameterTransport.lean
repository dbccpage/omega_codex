import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuousInParameter
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaFromParameter
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor

def EpsilonFactorTransportUnique : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) (r : ℕ) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r)
    (σ₂ σ₂' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsConjugateTransport₂ σb σ₂ → IsConjugateTransport₂ σb σ₂' →
  ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ), rankinSelbergEpsilon D τ σ₂ s = rankinSelbergEpsilon D τ σ₂' s

def EpsCont : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (w : RamanujanSelberg.Pl k)
    (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (s : ℂ),
  ∃ F F₂ : (Fin c.1 → ℝ) → ℂ, Continuous F ∧ Continuous F₂ ∧ ∀ t : Fin c.1 → ℝ,
    ((∃ (S : RamanujanSelberg.RealIsobaricSum k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r),
        IsPt c t S ∧ LocalCorrespondence.IsLocalLanglandsData a ε rr ∧ IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ)) →
      ∃ (S : RamanujanSelberg.RealIsobaricSum k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r),
        IsPt c t S ∧ LocalCorrespondence.IsLocalLanglandsData a ε rr ∧ IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) ∧ rankinSelbergEpsilon D τ σ s = F t) ∧
    ((∃ (S : RamanujanSelberg.RealIsobaricSum k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r)
        (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsPt c t S ∧ LocalCorrespondence.IsLocalLanglandsData a ε rr ∧ IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) ∧ IsConjugateTransport₂ σb σ₂) →
      ∃ (S : RamanujanSelberg.RealIsobaricSum k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r)
        (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsPt c t S ∧ LocalCorrespondence.IsLocalLanglandsData a ε rr ∧ IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
        rankinSelbergEpsilon D τ σ₂ s = F₂ t)

def EpsParT2 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.ParIso → EpsilonFactorTransportUnique → EpsCont → ArtinGalois.AutomorphicHeckeAnalysis.EpsilonOnSParameter.EpsParT
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs
