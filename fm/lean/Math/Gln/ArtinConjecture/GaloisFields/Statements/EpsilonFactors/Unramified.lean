import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ProductPieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces

def TemperedIsGeneric : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∀ (x : LocalCorrespondence.LF) (N : ℕ) (τ : LocalCorrespondence.Irr x N), 0 < N → (rr x N τ).IsTemperedParameter → τ.Generic

def UnramifiedTwistEpsilonFormula {k : Fld} [NumberField k] {w : RamanujanSelberg.Pl k} (rr : LocalCorrespondence.Rec) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {r : ℕ} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r)
    (c₀ : ℂ) (e f : ℤ) (u : ℝ) : Prop :=
  ∀ (N : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (ts : Multiset ℂ), r ≤ N → τ.Generic → ts.card = N → (∀ z ∈ ts, z ≠ 0) →
    (rr (LocalCorrespondence.lf w) N τ).IsTemperedParameter → IsUnramifiedWithPowerSums τ (psum ts) →
    ∀ s, rankinSelbergEpsilon D τ σ s = c₀ ^ N * ts.prod ^ e * ((LocalCorrespondence.lf w).q : ℂ) ^ (((N : ℤ) * f : ℤ) * s) *
      Complex.exp ((N : ℂ) * (u : ℂ) * Complex.I)

def EpsTw : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (w : RamanujanSelberg.Pl k)
    (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)), 0 < r →
  (∃ (c₀ : ℂ) (e f : ℤ) (u : Fin c.1 → ℝ), ∀ (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k), IsPt c t S →
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r,
      IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → UnramifiedTwistEpsilonFormula rr D σ c₀ e f (∑ b, u b * t b)) ∧
  ∃ (c₀ : ℂ) (e f : ℤ) (u : Fin c.1 → ℝ), ∀ (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k), IsPt c t S →
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
    ∀ (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r),
      IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ → UnramifiedTwistEpsilonFormula rr D σ₂ c₀ e f (∑ b, u b * t b)

def EpsUnr9b : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises → ParEx → GamUnr2 → SplitFamilyTemperedMember → TemperedIsGeneric → EpsTw → EpsUnrC
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered
