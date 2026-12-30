import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalIdentityProductLimit
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def AdmExB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n O : _) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (r : ℕ) : Prop :=
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ i μ, IsSupportedOffS T Tw n gc μ →
    ∀ v (c : Cf (base T) r) (t : Fin c.1 → ℝ),
    (∀ h : (places k).split v, ∃ S', IsPt c t S' ∧
      ∃ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
      IsobaricHasFiniteParameter rr (g.Qs v h).w S' (rr (g.Qs v h).x r σ₁) ∧ IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S' (rr _ r σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
      ∃ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h)),
        (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) ∧ IsUniformSplitFamily E) ∧
    ∀ h : ¬ (places k).split v, ∃ S', IsPt c t S' ∧
      ∃ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S' (rr (g.Qi v h).x r σ') ∧
      ∃ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h)),
        (g.Qi v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) ∧ IsUniformInertFamily E

def CentralCharactersUnitary (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n O : _) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v,
    (∀ h ω, (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) → IsUnitaryCharacter₂ ω) ∧
    ∀ h ω, (g.Qi v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) → IsUnitaryCharacter₂ ω

def LocValB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∃ (Av : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (εv : ArtinGalois.PW.Fam Tw → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Av v c t ≠ 0) ∧ (∀ v c, Continuous (Av v c)) ∧ (∀ i v c, Continuous (εv i v c)) ∧
    (∀ i (c : Cf (base T) r), ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, εv i v c t = 1) ∧
      ∀ t, ∏ v ∈ Z, εv i v c t = ∏ a, eps Tw i (c.2.1 a) (line M t a)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ →
      ∃ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
      (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧ (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) ∧
      ∀ v c t, (∀ h I, IsAdmissibleSplitMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t I →
          ContAt I M (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)) ∧
        ∀ h I, IsAdmissibleInertMean T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t I →
          ContAt I M (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)
end body

def AdmEx9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => AdmExB T gc g n O κ Tw S r
def StandardSystemCentralCharactersUnitary : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => CentralCharactersUnitary T gc g n O κ Tw S
def LocVal9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocValB T gc g R n O κ Tw S M r
def XLocId9 : Prop := LocalCorrespondence.LLC → AdmEx9 → StandardSystemCentralCharactersUnitary → LocVal9 → ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit.LocId9
end ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs
