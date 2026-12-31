import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness

def ContAt (I : ℂ → ℂ) (M : ℝ) (y : ℂ) : Prop :=
  ∃ (U : Set ℂ) (G : ℂ → ℂ), IsOpen U ∧ IsPreconnected U ∧ (M : ℂ) ∈ U ∧ DifferentiableOn ℂ G U ∧ G M = y ∧
    ∃ C : ℝ, ∀ s : ℂ, s.re < C → s ∈ U ∧ I s = G s

section loc
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def SplitMeanContinuesTo (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ) : Prop :=
  ∃ I, IsAdmissibleSplitMean T g n r v h (D.Φs v h) c t I ∧ ContAt I M y
def InertMeanContinuesTo (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : ¬ (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ) : Prop :=
  ∃ I, IsAdmissibleInertMean T g n r v h (D.Φi v h) c t I ∧ ContAt I M y
end loc

def HvC {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (i : W.Fam) (v : B.V) (fv : grp W.n (B.split v) → ℂ) {m : ℕ}
    (π : Fin m → B.Form) (t : Fin m → ℝ) (M : ℝ) : ℂ :=
  if h : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -ϑ / 8 < u.re} ∧ ∀ u : ℂ, |u.re| < ϑ / 8 →
      G u = ∫ g, fv (g v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (ArtinGalois.AutomorphicHeckeAnalysis.L6.dz W π (fun a => B.star (π a))
        ((fun a => u + t a * I), (fun a => -(u + t a * I)))) g ∂W.μK
  then h.choose M else 0

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def LocIdB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∃ (Av : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (εv : ArtinGalois.PW.Fam Tw → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Av v c t ≠ 0) ∧ (∀ v c, Continuous (Av v c)) ∧ (∀ i v c, Continuous (εv i v c)) ∧
    (∀ i (c : Cf (base T) r), ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, εv i v c t = 1) ∧
      ∀ t, ∏ v ∈ Z, εv i v c t = ∏ a, eps Tw i (c.2.1 a) (line M t a)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ →
      (∀ v, (∀ h ω, (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) → IsUnitaryCharacter₂ ω) ∧
        ∀ h ω, (g.Qi v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) → IsUnitaryCharacter₂ ω) ∧
      ∃ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
      (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧ (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) ∧
      ∀ v c t, (∀ h, SplitMeanContinuesTo T g n r M v (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) h c t
          (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)) ∧
        ∀ h, InertMeanContinuesTo T g n r M v (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ) h c t
          (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)

def ProdLimB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    ∀ c : Cf (base T) r, (∀ v, Continuous fun t => HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M) ∧
      (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P : Finset (places k).V, ∀ t ∈ Kc,
        ‖∏ v ∈ P, HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M‖ ≤ B) ∧
      ∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc →
        TendstoUniformlyOn (fun (P : Finset (places k).V) t => ∏ v ∈ P, HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)
          (fun t => ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)) Filter.atTop Kc
end body

def LocId9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocIdB T gc g R n O κ Tw S M r
def ProdLim9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ProdLimB T gc g R n Tw M r

end ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit
