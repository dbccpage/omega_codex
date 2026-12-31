import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductPieces
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonOnSParameter
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor

def EpsParT : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (w : RamanujanSelberg.Pl k)
    (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (s : ℂ),
  ∃ F F₂ : (Fin c.1 → ℝ) → ℂ, Continuous F ∧ Continuous F₂ ∧ ∀ (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k), IsPt c t S →
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
    (∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → rankinSelbergEpsilon D τ σ s = F t) ∧
    ∀ (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      rankinSelbergEpsilon D τ σ₂ s = F₂ t

def EpsilonOnSOfParameter : Prop := EpsParT → ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces.EpsOnS9
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonOnSParameter
