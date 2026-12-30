import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def StripIdB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (r : ℕ) : Prop := let W := W0 T Tw n gc
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
    ∀ v, v ∉ W.S → ∀ (c : Cf (base T) r) t,
    (∀ h (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S', IsPt c t S' →
      ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
      IsobaricHasFiniteParameter rr (g.Qs v h).w S' (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S' (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h)),
      (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) → IsUniformSplitFamily E → (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
      (∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace) →
      ∃ Eps : ℂ → ℂ, Differentiable ℂ Eps ∧
        (∀ o u, Eps u = rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + u) * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + u)) ∧
        ∀ u : ℂ, |u.re| < th R / 8 →
          ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + u) * rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + u)) ∂E.μ =
            Eps u * LocalExponentialFactor v (DualShiftDifference W c.2.1 t u) * ∫ x, f v (x v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (DualShiftDifference W c.2.1 t u) x ∂W.μK) ∧
    ∀ h (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S', IsPt c t S' →
      ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S' (rr (g.Qi v h).x r σ') →
      ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h)),
      (g.Qi v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) → IsUniformInertFamily E →
      (∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace) →
      ∃ Eps : ℂ → ℂ, Differentiable ℂ Eps ∧ (∀ o u, Eps u = rankinSelbergEpsilon (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + u)) ∧
        ∀ u : ℂ, |u.re| < th R / 8 →
          ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + u) ∂E.μ =
            Eps u * LocalExponentialFactor v (DualShiftDifference W c.2.1 t u) * ∫ x, f v (x v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (DualShiftDifference W c.2.1 t u) x ∂W.μK
end body

def StripId9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => StripIdB T gc g R n O κ Tw S r
def XLocVal9N2 : Prop := StripId9 → StandardSystemMeanContinuation → StandardSystemMeanEqEpsilon → EpsProd9 → LocVal9N
end ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity
