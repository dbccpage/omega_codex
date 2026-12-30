import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def LamEx : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a εf rr → ∃ lam : ℂ, Q.Lam εf lam

def LocUniq' : Prop := ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → LamEx → ∀ (k : Fld) [NumberField k] [IsCMField k]
    (g : GlobalChoices k) (n r : ℕ) (v : (places k).V), 0 < r → 2 * r < 2 * n + 1 →
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  (∀ (h : ¬ (places k).split v) (σ' : LocalCorrespondence.Irr (g.Qi v h).x r), σ'.Generic → HasExponentsBelowHalf σ' → (∃ ωP, σ'.IsCentralCharacter ωP) →
    ∀ (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
      (ω ω' : (g.Qi v h).x.Kˣ →* ℂˣ) (E E' : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) Φ),
      (g.Qi v h).Test ω Φ → IsUnitaryCharacter₂ ω → IsUniformInertFamily E → (g.Qi v h).Test ω' Φ → IsUnitaryCharacter₂ ω' → IsUniformInertFamily E' →
      ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness.IsRationalOnLeftHalfPlane (fun s => ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) (g.Qi v h).x.q ∧
      ∃ C : ℝ, ∀ s : ℂ, s.re < C → ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ =
        ∫ o, E'.f o * rankinSelbergGamma (g.Qi v h).Dx (E'.τ o) σ' (1 / 2 + s) ∂E'.μ) ∧
  ∀ (h : (places k).split v) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r), σ₁.Generic → σ₂.Generic → HasExponentsBelowHalf σ₁ → HasExponentsBelowHalf σ₂ →
    (∃ ω₁, σ₁.IsCentralCharacter ω₁) → (∃ ω₂, σ₂.IsCentralCharacter ω₂) →
    ∀ (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
      (ω ω' : (g.Qs v h).x.Kˣ →* ℂˣ) (E E' : SplitWhittakerFamily (g.Qs v h) (2 * n) Φ),
      (g.Qs v h).Test ω Φ → IsUnitaryCharacter₂ ω → IsUniformSplitFamily E → (g.Qs v h).Test ω' Φ → IsUnitaryCharacter₂ ω' → IsUniformSplitFamily E' →
      ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness.IsRationalOnLeftHalfPlane (fun s => ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
        rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) (g.Qs v h).x.q ∧
      ∃ C : ℝ, ∀ s : ℂ, s.re < C → ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ =
        ∫ o, E'.f o * (rankinSelbergGamma (g.Qs v h).D (E'.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma (g.Qs v h).Dm (E'.τ₂ o) σ₂ (1 / 2 + s)) ∂E'.μ

def ParGen : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k),
  IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ w : RamanujanSelberg.Pl k,
    (∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → σ.Generic ∧ HasExponentsBelowHalf σ ∧ ∃ ωP, σ.IsCentralCharacter ωP) ∧
    ∀ (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      σ₂.Generic ∧ HasExponentsBelowHalf σ₂ ∧ ∃ ω₂, σ₂.IsCentralCharacter ω₂

def GamPar : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (S S' : RamanujanSelberg.RealIsobaricSum k),
  IsPt c t S → IsPt c t S' → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (a' : LocalCorrespondence.ArtinMapFamily) (ε' : LocalCorrespondence.EpsilonFactorFunction) (rr' : LocalCorrespondence.Rec),
    LocalCorrespondence.IsLocalLanglandsData a ε rr → LocalCorrespondence.IsLocalLanglandsData a' ε' rr' → ∀ w : RamanujanSelberg.Pl k,
    (∀ σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → IsobaricHasFiniteParameter rr' w S' (rr' (LocalCorrespondence.lf w) r σ') →
      ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ), rankinSelbergGamma D τ σ s = rankinSelbergGamma D τ σ' s) ∧
    ∀ (σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ σ₂' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r),
      IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) → IsobaricHasFiniteParameter rr' (conjOf w) S' (rr' _ r σb') → IsConjugateTransport₂ σb σ₂ → IsConjugateTransport₂ σb' σ₂' →
      ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ), rankinSelbergGamma D τ σ₂ s = rankinSelbergGamma D τ σ₂' s
end ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData
