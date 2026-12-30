import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.AdmissibleConfigurations
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.UniquenessFixedParameters
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs

def ParEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (t : Fin c.1 → ℝ)
    (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∃ S : RamanujanSelberg.RealIsobaricSum k, IsPt c t S ∧ ∀ w : RamanujanSelberg.Pl k,
  ∃ (σ₁ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r),
    IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ₁) ∧ IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) ∧ IsConjugateTransport₂ σb σ₂

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def SplitFamilyMeanContinues (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n r : ℕ) (Tw : Tower2 k) (i : ArtinGalois.PW.Fam Tw)
    (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ) (M : ℝ) (v : (places k).V) (h : (places k).split v)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (c : Cf (base T) r) (t : Fin c.1 → ℝ)
    (y : ℂ) : Prop := let W := W0 T Tw n gc
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S, IsPt c t S →
  ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
    IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
  ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) Φ), (g.Qs v h).Test ω Φ → IsUniformSplitFamily E →
    (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) →
    (if v ∈ W.S then (∀ o, E.f o = 1 ∧ Φ = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ ∀ t' ∈ i.2.1,
        ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ, Tw.Member i.1 t' ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ →
          ArtinGalois.Aut.Loc (g.Qs v h).w φ (E.τ₁ o))
      else ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace) →
    ContAt (fun s => ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
      rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) M y

def InertFamilyMeanContinues (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n r : ℕ) (Tw : Tower2 k)
    (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ) (M : ℝ) (v : (places k).V) (h : ¬ (places k).split v)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (c : Cf (base T) r) (t : Fin c.1 → ℝ)
    (y : ℂ) : Prop := let W := W0 T Tw n gc
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S, IsPt c t S →
  ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
  ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) Φ), (g.Qi v h).Test ω Φ → IsUniformInertFamily E →
    (∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
      IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace) →
    ContAt (fun s => ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) M y

def FamilyLocalValueIdentity (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∃ (Av : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (εv : ArtinGalois.PW.Fam Tw → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Av v c t ≠ 0) ∧ (∀ v c, Continuous (Av v c)) ∧ (∀ i v c, Continuous (εv i v c)) ∧
    (∀ i (c : Cf (base T) r), ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, εv i v c t = 1) ∧
      ∀ t, ∏ v ∈ Z, εv i v c t = ∏ a, eps Tw i (c.2.1 a) (line M t a)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
      (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
      IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
      ∀ v c t, (∀ h, SplitFamilyMeanContinues T gc g n r Tw i f M v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t
          (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)) ∧
        ∀ h, InertFamilyMeanContinues T gc g n r Tw f M v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t
          (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)
end body

def LocVal9N : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => FamilyLocalValueIdentity T gc g R n O κ Tw S M r
def XLocId9N : Prop := LocalCorrespondence.LLC → ParEx → StandardSystemCentralCharactersUnitary → LocVal9N → ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit.LocId9
end ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

namespace ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs
section unit
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def IsAdmissibleSplitMeanUnitary (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (v : (places k).V) (h : (places k).split v)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (c : Cf (base T) r) (t : Fin c.1 → ℝ)
    (I : ℂ → ℂ) : Prop :=
  ∃ S, IsPt c t S ∧ ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
    ∃ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
    IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) ∧ IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
    ∃ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) Φ), (g.Qs v h).Test ω Φ ∧ IsUnitaryCharacter₂ ω ∧ IsUniformSplitFamily E ∧
    I = fun s => ∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) * rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ
def InertAdmissibleMeanUnitary (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (v : (places k).V) (h : ¬ (places k).split v)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (c : Cf (base T) r) (t : Fin c.1 → ℝ)
    (I : ℂ → ℂ) : Prop :=
  ∃ S, IsPt c t S ∧ ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr ∧
    ∃ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') ∧
    ∃ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) Φ), (g.Qi v h).Test ω Φ ∧ IsUnitaryCharacter₂ ω ∧ IsUniformInertFamily E ∧
    I = fun s => ∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ
def LocalIdentityUnitaryMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop :=
  ∃ (Av : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (εv : ArtinGalois.PW.Fam Tw → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Av v c t ≠ 0) ∧ (∀ v c, Continuous (Av v c)) ∧ (∀ i v c, Continuous (εv i v c)) ∧
    (∀ i (c : Cf (base T) r), ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, εv i v c t = 1) ∧
      ∀ t, ∏ v ∈ Z, εv i v c t = ∏ a, eps Tw i (c.2.1 a) (line M t a)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ →
      ∃ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
      (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧ (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) ∧
      ∀ v c t, (∀ h, ∃ I, IsAdmissibleSplitMeanUnitary T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t I ∧
          ContAt I M (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)) ∧
        ∀ h, ∃ I, InertAdmissibleMeanUnitary T g n r v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t I ∧
          ContAt I M (Av v c t * εv i v c t * HvC (W0 T Tw n gc) (th R) i v (f v) c.2.1 t M)
def UnitExB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v,
    (∀ h, ∃ ω, (g.Qs v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) ∧ IsUnitaryCharacter₂ ω) ∧
    ∀ h, ∃ ω, (g.Qi v h).Test ω ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) ∧ IsUnitaryCharacter₂ ω
end unit
def LocId9U : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalIdentityUnitaryMean T gc g R n O κ Tw S M r
def UnitEx9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => UnitExB T gc g n O κ Tw S
def UnitaryLocalIdentityOfLocalValue : Prop := LocalCorrespondence.LLC → ParEx → UnitEx9 → LocVal9N → LocId9U
end ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

namespace ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs

def rankinSelbergEpsilon {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (s : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε then h.choose_spec.choose_spec.choose s else 0
def frobeniusDetProduct {x : LocalCorrespondence.LF} {m : ℕ} (V : LocalCorrespondence.WD x m) (Φ : x.W) (ts : Multiset ℂ) (s : ℂ) : ℂ :=
  (ts.map fun t => LocalCorrespondence.detOn (1 - (t * (x.q : ℂ) ^ (-s)) • V.ρ Φ) V.inertiaInvariantsKerMonodromy).prod
def dualFrobeniusDetProduct {x : LocalCorrespondence.LF} {m : ℕ} (Vd : LocalCorrespondence.WD x m) (Φ : x.W) (ts : Multiset ℂ) (s : ℂ) : ℂ :=
  (ts.map fun t => LocalCorrespondence.detOn (1 - (t⁻¹ * (x.q : ℂ) ^ (-(1 - s))) • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy).prod
def psum (ts : Multiset ℂ) (j : ℕ) : ℂ := (ts.map (· ^ j)).sum

def GamUnr : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ)
    (σ : LocalCorrespondence.Irr x m), σ.Generic → ∃ (c₀ : ℂ) (e f : ℤ), ∀ (N : ℕ) (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ), m ≤ N →
    ts.card = N → (∀ t ∈ ts, t ≠ 0) → (rr x N τ).IsTemperedParameter → IsUnramifiedWithPowerSums τ (psum ts) →
    (∀ s, rankinSelbergEpsilon D τ σ s = c₀ ^ N * ts.prod ^ e * (x.q : ℂ) ^ (((N : ℤ) * f : ℤ) * s)) ∧
    (∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → ∀ Vd : LocalCorrespondence.WD x m, (rr x m σ).IsDual Vd →
      ∀ s, rankinSelbergGamma D τ σ s = rankinSelbergEpsilon D τ σ s * frobeniusDetProduct (rr x m σ) Φ ts s / dualFrobeniusDetProduct Vd Φ ts s) ∧
    ∀ τ' : LocalCorrespondence.Irr x N, τ.IsDual τ' → IsUnramifiedWithPowerSums τ' (psum (ts.map (·⁻¹)))

def RootsPt : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k),
  IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ w : RamanujanSelberg.Pl k,
  let F (u : RamanujanSelberg.Pl k) (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) r) : Prop := ∀ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 →
    (∀ X : ℂ, LocalCorrespondence.detOn (1 - X • V.ρ Φ) V.inertiaInvariantsKerMonodromy = ∏ b, ((roots (c.2.1 b).out.1 u).map fun α =>
      1 - α * ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (-(t b * I)) * X).prod) ∧
    ∀ Vd : LocalCorrespondence.WD (LocalCorrespondence.lf w) r, V.IsDual Vd → ∀ X : ℂ, LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy =
      ∏ b, ((roots ((base T).star (c.2.1 b)).out.1 (conjOf u)).map fun α =>
        1 - α * ((RamanujanSelberg.q u : ℝ) : ℂ) ^ (t b * I) * X).prod
  (∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsobaricHasFiniteParameter rr w S (rr (LocalCorrespondence.lf w) r σ) → F w (rr (LocalCorrespondence.lf w) r σ)) ∧
  ∀ (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsobaricHasFiniteParameter rr (conjOf w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
    F (conjOf w) (rr (LocalCorrespondence.lf w) r σ₂)

def RootBd : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (R : ℕ) (π : (base T).Form), (base T).rank π ≤ R →
  ∀ (w : RamanujanSelberg.Pl k), ∀ α ∈ roots π.out.1 w, ‖α‖ ≤ (RamanujanSelberg.q w : ℝ) ^ ((1 : ℝ) / 2 - th R)

def pairEulerPolynomial₂ (as ts : Multiset ℂ) (X : ℂ) : ℂ := (as.bind fun α => ts.map fun t => 1 - α * t * X).prod
section expl
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def localGammaNumerator (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) (w : RamanujanSelberg.Pl k)
    (ts : Multiset ℂ) (u : ℂ) : ℂ :=
  ∏ b, pairEulerPolynomial₂ (roots (π b).out.1 w) ts (((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(1 / 2 + u)))
def localGammaDenominator (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) (w : RamanujanSelberg.Pl k)
    (ts : Multiset ℂ) (u : ℂ) : ℂ :=
  ∏ b, pairEulerPolynomial₂ (roots ((base T).star (π b)).out.1 (conjOf w)) (ts.map (·⁻¹))
    (((RamanujanSelberg.q w : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (u - 1 / 2))
def ratio (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw)
    (v : (places k).V) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ) (g : (W0 T Tw n gc).K) (u : ℂ) : ℂ :=
  if (places k).split v then
    let Z := ((W0 T Tw n gc).ζ i v : ℂ) • (g v).val.val
    let ts := Z.charpoly.roots
    let tb := (Z.map (starRingEnd ℂ)).charpoly.roots
    localGammaNumerator T π t v.1 ts u * localGammaNumerator T π t (conjOf v.1) tb u / (localGammaDenominator T π t v.1 ts u * localGammaDenominator T π t (conjOf v.1) tb u)
  else localGammaNumerator T π t v.1 (g v).val.val.charpoly.roots u / localGammaDenominator T π t v.1 (g v).val.val.charpoly.roots u
end expl

def LocalExponentialFactor {B : Base} (v : B.V) (a : B.P → ℂ) : ℂ :=
  exp (∑' p : {p : B.P // pl p = v}, mu p.1 * a p.1 / (Real.sqrt (deg p.1) : ℂ) +
    (∑' p : {p : B.P // pl p = v}, a p.1 * a (bar p.1)) / 2)
def DualShiftDifference {B : Base} (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ) (u : ℂ) : B.P → ℂ :=
  ArtinGalois.AutomorphicHeckeAnalysis.L6.dz W π (fun a => B.star (π a)) ((fun a => u + t a * I), (fun a => -(u + t a * I)))
def IsStripContinuation {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (v : B.V) {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ) (M : ℝ)
    (U : Set ℂ) (G : ℂ → ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ (M : ℂ) ∈ U ∧ U ⊆ {u : ℂ | -ϑ / 8 < u.re} ∧ {u : ℂ | |u.re| < ϑ / 8} ⊆ U ∧
    DifferentiableOn ℂ G U ∧ ∀ u : ℂ, |u.re| < ϑ / 8 → G u = LocalExponentialFactor v (DualShiftDifference W π t u)
def AvC {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (v : B.V) {m : ℕ} (π : Fin m → B.Form) (t : Fin m → ℝ) (M : ℝ) : ℂ :=
  if h : ∃ U G, IsStripContinuation W ϑ v π t M U G then h.choose_spec.choose M else 0

def ExpId : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n R r : ℕ)
    (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (c : Cf (base T) r) (t : Fin c.1 → ℝ), v ∉ (W0 T Tw n gc).S →
  (∀ b, ∀ w ∈ ({v.1, conjOf v.1, conjOf (conjOf v.1)} : Set (RamanujanSelberg.Pl k)), ∀ α ∈ roots (c.2.1 b).out.1 w + roots ((base T).star (c.2.1 b)).out.1 w,
    ‖α‖ ≤ (RamanujanSelberg.q w : ℝ) ^ ((1 : ℝ) / 2 - th R)) →
  ∀ (g : (W0 T Tw n gc).K) (u : ℂ), |u.re| < th R / 8 →
    ratio T Tw n gc i v c.2.1 t g u = LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u) *
      ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (DualShiftDifference (W0 T Tw n gc) c.2.1 t u) g

section named
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
def EpsPartS (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n r : ℕ) (Tw : Tower2 k) (i : ArtinGalois.PW.Fam Tw)
    (M : ℝ) (v : (places k).V) (h : (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ) : Prop :=
  let W := W0 T Tw n gc
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S, IsPt c t S →
  ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
    IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
  ∀ τ₁ τ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), (rr _ _ τ₁).IsTemperedParameter → (rr _ _ τ₂).IsTemperedParameter → τ₁.IsDual τ₂ →
    (if v ∈ W.S then ∀ t' ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
        Tw.Member i.1 t' ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ τ₁
      else ∃ g' : grp n ((places k).split v), IsUnramifiedWithPowerSums τ₁ fun m => (((W.ζ i v : ℂ) • g'.val.val) ^ m).trace) →
    rankinSelbergEpsilon (g.Qs v h).D τ₁ σ₁ (1 / 2 + M) * rankinSelbergEpsilon (g.Qs v h).Dm τ₂ σ₂ (1 / 2 + M) = y
def EpsPartI (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V)
    (h : ¬ (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (y : ℂ) : Prop :=
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ S, IsPt c t S →
  ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
  ∀ τ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1), (rr _ _ τ).IsTemperedParameter →
    (∃ g' : grp n ((places k).split v), IsUnramifiedWithPowerSums τ fun m => (g'.val.val ^ m).trace) →
    rankinSelbergEpsilon (g.Qi v h).Dx τ σ' (1 / 2 + M) = y
def familyEpsilonPart (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n r : ℕ) (Tw : Tower2 k) (M : ℝ)
    (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) (c : Cf (base T) r) (t : Fin c.1 → ℝ) : ℂ :=
  if h : (places k).split v then (if hy : ∃ y, EpsPartS T gc g n r Tw i M v h c t y then hy.choose else 1)
  else (if hy : ∃ y, EpsPartI T g n r M v h c t y then hy.choose else 1)

def EpsProdB (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) :
    Prop :=
  (∀ i v (c : Cf (base T) r) t, (∀ h, ∃ y, EpsPartS T gc g n r Tw i M v h c t y) ∧ ∀ h, ∃ y, EpsPartI T g n r M v h c t y) ∧
  (∀ i v (c : Cf (base T) r), Continuous (familyEpsilonPart T gc g n r Tw M i v c)) ∧
  ∀ i (c : Cf (base T) r), ∃ Z : Finset (places k).V, (∀ v ∉ Z, ∀ t, familyEpsilonPart T gc g n r Tw M i v c t = 1) ∧
    ∀ t, ∏ v ∈ Z, familyEpsilonPart T gc g n r Tw M i v c t = ∏ a, eps Tw i (c.2.1 a) (line M t a)

def LocalMeanContinuation (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop := let W := W0 T Tw n gc
  (∀ v (c : Cf (base T) r) t, (∃ U G, IsStripContinuation W (th R) v c.2.1 t M U G) ∧ AvC W (th R) v c.2.1 t M ≠ 0) ∧
  (∀ v (c : Cf (base T) r), Continuous fun t => AvC W (th R) v c.2.1 t M) ∧
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
    ∀ v (c : Cf (base T) r) t,
    (∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u : ℂ | -th R / 8 < u.re} ∧ ∀ u : ℂ, |u.re| < th R / 8 →
      G u = ∫ x, f v (x v) * ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ W i v (DualShiftDifference W c.2.1 t u) x ∂W.μK) ∧
    (v ∉ W.S →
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
          {s : ℂ | s.re < th R / 8})

def FamilyMeanEqEpsilonOnS (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) : Prop := let W := W0 T Tw n gc
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ,
    (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) μ) → (∀ v, (∀ p ∈ μ.support, pl p ≠ v) → f v = 1) →
    IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi →
    ∀ v ∈ W.S, ∀ (c : Cf (base T) r) t,
      (∀ h, SplitFamilyMeanContinues T gc g n r Tw i f M v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φs v h) c t (familyEpsilonPart T gc g n r Tw M i v c t)) ∧
      ∀ h, InertFamilyMeanContinues T gc g n r Tw f M v h ((ArtinGalois.AutomorphicHeckeAnalysis.L10.DsW S i μ).Φi v h) c t (familyEpsilonPart T gc g n r Tw M i v c t)
end named

def StandardSystemMeanContinuation : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalMeanContinuation T gc g R n O κ Tw S M r
def StandardSystemMeanEqEpsilon : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => FamilyMeanEqEpsilonOnS T gc g n O κ Tw S M r
def EpsProd9 : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => EpsProdB T gc g n Tw M r
def XLocVal9N : Prop := ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniquenessFixedData.ParGen → GamUnr → RootsPt → RootBd → ExpId → StandardSystemMeanContinuation → StandardSystemMeanEqEpsilon → EpsProd9 → LocVal9N
end ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue
