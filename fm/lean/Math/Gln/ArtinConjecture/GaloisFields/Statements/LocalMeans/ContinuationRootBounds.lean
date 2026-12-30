import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

def RootLo : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (R : ℕ) (π : (base T).Form), (base T).rank π ≤ R →
  ∀ (w : RamanujanSelberg.Pl k), ∀ α ∈ roots π.out.1 w, α ≠ 0 → (RamanujanSelberg.q w : ℝ) ^ (-((1 : ℝ) / 2 - th R)) ≤ ‖α‖

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def AContB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) : Prop :=
  let W := W0 T Tw n gc
  (∀ v (c : Cf (base T) r) t, (∃ U G, IsStripContinuation W (th R) v c.2.1 t M U G) ∧ AvC W (th R) v c.2.1 t M ≠ 0) ∧
  (∀ v (c : Cf (base T) r), Continuous fun t => AvC W (th R) v c.2.1 t M)

def EvContB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop := let W := W0 T Tw n gc
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
    ∀ v (c : Cf (base T) r) t,
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -th R / 8 < u.re} ∧ ∀ u : ℂ, |u.re| < th R / 8 →
      G u = ∫ x, f v (x v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (DualShiftDifference W c.2.1 t u) x ∂W.μK

def GamHolB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop := let W := W0 T Tw n gc
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
    ∀ v (c : Cf (base T) r) t, v ∉ W.S →
      (∀ h (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S', IsPt c t S' →
        ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
        IsobaricHasFiniteParameter rr (g.Qs v h).w S' (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S' (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
        ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h)),
        (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) → IsUniformSplitFamily E → (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
        (∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
          IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace) →
        DifferentiableOn ℂ (fun s => ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) {s : ℂ | s.re < th R / 8}) ∧
      ∀ h (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S', IsPt c t S' →
        ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S' (rr (g.Qi v h).x r σ') →
        ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h)),
        (g.Qi v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) → IsUniformInertFamily E →
        (∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
          IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace) →
        DifferentiableOn ℂ (fun s => ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ)
          {s : ℂ | s.re < th R / 8}
end body

def ACont9 : Prop := RootBd → RootLo →
  ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => AContB T gc R n Tw M r
def EvCont9 : Prop := RootBd →
  ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EvContB T gc g R n O κ Tw S M r
def GamHol9 : Prop := RootBd → RootsPt → GamUnr →
  ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => GamHolB T gc g R n O κ Tw S M r
def ContX9 : Prop := RootBd → RootLo → RootsPt → GamUnr → StandardSystemMeanContinuation
def ContinuationOfPieces : Prop := ACont9 → EvCont9 → GamHol9 → ContX9
end ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds
