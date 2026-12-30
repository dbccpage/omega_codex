import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def IsAdmissibleInertMean {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (v : (places k).V) (h : ¬ (places k).split v)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (c : Cf (base T) r) (t : Fin c.1 → ℝ)
    (I : ℂ → ℂ) : Prop :=
  ∃ S, IsPt c t S ∧ ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
    ∃ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') ∧
    ∃ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) Φ), (g.Qi v h).Test ω Φ ∧ IsUniformInertFamily E ∧
    I = fun s => ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ

def IsAdmissibleSplitMean {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (v : (places k).V) (h : (places k).split v)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (c : Cf (base T) r) (t : Fin c.1 → ℝ)
    (I : ℂ → ℂ) : Prop :=
  ∃ S, IsPt c t S ∧ ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
    ∃ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
    IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) ∧ IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
    ∃ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) Φ), (g.Qs v h).Test ω Φ ∧ IsUniformSplitFamily E ∧
    I = fun s => ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ

def IsRationalOnLeftHalfPlane (I : ℂ → ℂ) (q : ℕ) : Prop :=
  ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧ ∃ C : ℝ, ∀ s : ℂ, s.re < C → I s * hb.eval ((q : ℂ) ^ (-s)) = ha.eval ((q : ℂ) ^ (-s))

def LocUniq : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (v : (places k).V)
    (c : Cf (base T) r) (t : Fin c.1 → ℝ),
  (∀ (h : ¬ (places k).split v) (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (I I' : ℂ → ℂ),
    IsAdmissibleInertMean T g n r v h Φ c t I → IsAdmissibleInertMean T g n r v h Φ c t I' → IsRationalOnLeftHalfPlane I (g.Qi v h).x.q ∧
      ∃ C : ℝ, ∀ s : ℂ, s.re < C → I s = I' s) ∧
  ∀ (h : (places k).split v) (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (I I' : ℂ → ℂ),
    IsAdmissibleSplitMean T g n r v h Φ c t I → IsAdmissibleSplitMean T g n r v h Φ c t I' → IsRationalOnLeftHalfPlane I (g.Qs v h).x.q ∧
      ∃ C : ℝ, ∀ s : ℂ, s.re < C → I s = I' s
end ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness
