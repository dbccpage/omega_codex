import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValuesSupercuspidal
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def EpsConstB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop := let W := W0 T Tw n gc
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
    ∀ v ∈ W.S, ∀ (c : Cf (base T) r) t h, (∃ y, EpsPartS T gc g n r Tw i M v h c t y) →
      ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S', IsPt c t S' →
        ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
        IsobaricHasFiniteParameter rr (g.Qs v h).w S' (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S' (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
        ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h)),
        (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) → IsUniformSplitFamily E → (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
        (∀ o, E.f o = 1 ∧ (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ ∀ t' ∈ i.2.1,
          ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t' ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
            ArtinGalois.Aut.Loc (g.Qs v h).w φ (E.τ₁ o)) →
        (∀ o, (E.τ₁ o).SC ∧ (E.τ₁ o).Generic ∧ (E.τ₂ o).SC ∧ (E.τ₂ o).Generic) →
        ∀ o o' (s : ℂ), rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o) σ₁ s * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o) σ₂ s =
          rankinSelbergEpsilon (g.Qs v h).D (E.τ₁ o') σ₁ s * rankinSelbergEpsilon (g.Qs v h).Dm (E.τ₂ o') σ₂ s
end body

def EpsConstS : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EpsConstB T gc g n O κ Tw S M r
def OnSd9J : Prop := EpsConstS → ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue.StandardSystemSupercuspidalMean
end ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductConstancy
