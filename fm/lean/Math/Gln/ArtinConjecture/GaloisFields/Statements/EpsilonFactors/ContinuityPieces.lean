import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Continuity
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor

def GenericOfNonzeroWhittaker : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (τ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 →
  (∃ W ∈ τ.Wh ψ, W ≠ 0) → τ.Generic

def EpsilonFactorConjugateTransport : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ)
    (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N), ∃ (D' : LocalCorrespondence.Ms (LocalCorrespondence.lf (conjOf w))) (τ' : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) N),
  ∀ (r : ℕ) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsConjugateTransport₂ σb σ₂ →
    ∀ s : ℂ, rankinSelbergEpsilon D τ σ₂ s = rankinSelbergEpsilon D' τ' σb s

def ExplPt : Prop := ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.GenPt → ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K]
    [NumberField L] (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (w : RamanujanSelberg.Pl k)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∃ (κ : ℂ) (d : Fin c.1 → ℕ) (σa : ∀ i, LocalCorrespondence.Irr (LocalCorrespondence.lf w) (d i)), (∀ i, 0 < d i ∧ (σa i).Generic) ∧
    ∀ t : Fin c.1 → ℝ, ∃ (S : RamanujanSelberg.RealIsobaricSum k) (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) r), IsPt c t S ∧ IsobaricHasFiniteParameter rr w S V ∧
      LocalCorrespondence.WD.IsSum (fun i => rr (LocalCorrespondence.lf w) (d i) (σa i)) (fun i => (t i : ℂ) * κ) V

def EpsSum : Prop := ∀ (x : LocalCorrespondence.LF) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∀ (D : LocalCorrespondence.Ms x) (N : ℕ) (τ : LocalCorrespondence.Irr x N), τ.Generic → ∀ (m : ℕ) (d : Fin m → ℕ) (σa : ∀ i, LocalCorrespondence.Irr x (d i)),
    (∀ i, 0 < d i ∧ d i ≤ N ∧ (σa i).Generic) →
  ∃ g : Fin m → ℂ → ℂ, (∀ i, Continuous (g i)) ∧ ∀ (r : ℕ) (σ : LocalCorrespondence.Irr x r) (z : Fin m → ℂ) (V : LocalCorrespondence.WD x r),
    0 < r → r ≤ N → σ.Generic → LocalCorrespondence.WD.IsSum (fun i => rr x (d i) (σa i)) z V → (rr x r σ).Iso V →
      ∀ s : ℂ, rankinSelbergEpsilon D τ σ s = ∏ i, g i (s + z i)

def EpsContJ : Prop := ArtinGalois.AutomorphicHeckeAnalysis.GenericPointParameter.GenPt → ArtinGalois.AutomorphicHeckeAnalysis.GammaParameterIsobaric.ParIso → GenericOfNonzeroWhittaker → EpsilonFactorConjugateTransport → ExplPt → EpsSum →
  ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs.EpsCont
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces
