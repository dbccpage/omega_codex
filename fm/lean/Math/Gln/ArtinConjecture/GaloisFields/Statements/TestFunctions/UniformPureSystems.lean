import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalDataLift
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitMean
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L8
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
def IsUniformPureDatum {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (i : ArtinGalois.PW.Fam Tw)
    (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ) (Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) : Prop := let W := W0 T Tw n gc
    (∀ s, g.InAdelicSymmetricSpace s → Φ s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) ∧
    (∀ᶠ v in Filter.cofinite, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) = 1) ∧
    (∀ v h, ∃ (ω : _) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) ∧ IsUniformSplitFamily E ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
      if v ∈ W.S then (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
          Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ (E.τ₁ o))
      else ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace) ∧
    ∀ v h, ∃ (ω : _) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (Φi v h)), (g.Qi v h).Test ω (Φi v h) ∧ IsUniformInertFamily E ∧
      ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace
def HasUniformLocalData {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∃ Φs Φi f, (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧
    (∀ᶠ v in Filter.cofinite, f v = 1) ∧ IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) Φs Φi
def SysEx2 : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ (O : ℝ) (κ₀ : ℕ), ∀ (κ : ℕ) (Tw : Tower2 k),
  Tw.N = 2 * n + 1 → κ₀ ≤ κ → κ ≤ Tw.Gap → ∃ S : Sys T Tw n gc g κ O, HasUniformLocalData S
def UniformPureSystemEstimate : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ n₀, ∀ n ≥ n₀, ∀ O, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, HasUniformLocalData S → M₀ < M → M < 2 * M₀ →
    ∀ r ∈ Finset.Icc 1 R, ∀ i i' μ μ' (Λ Λ' : ConfigurationMeasure k), IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' → IsLam g _ r (S.Φ i μ) M Λ →
      IsLam g _ r (S.Φ i' μ') M Λ' → ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * ((∏ a, eps Tw i' (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i' (mon T Tw n gc i' μ') c.2.1 (line M t)) *
          Λ.d c.2.1 t ∂Λ.ν c.2.1 =
        ∫ t, F t * ((∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)) *
          Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def GeometricSideOfUniformSystems : Prop := Coef → GlEx → SysEx2 → SpectralSideExpansion → OrbitDecomposition₄ → LamN → L4N → UniformPureSystemEstimate → MassEstimate → L6 → L6H → FamilyFunctionalEquation₃ → Geo

def E7 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) {r : ℕ} (c : Cf (base T) r) (t : Fin c.1 → ℝ) : ℂ :=
  (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)


section hyb
variable {k : Fld} [NumberField k] [IsCMField k]
structure FiniteLocalData (g : GlobalChoices k) (n : ℕ) where
  Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ
  Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ
variable {g : GlobalChoices k} {n : ℕ}
def FiniteLocalData.Φ (D : FiniteLocalData g n) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ := ∏ᶠ v, if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val
  else D.Φi v h (cpt (g.Qi v h).w s).val
def FiniteLocalData.IsAdmissibleLocalData₂ (D : FiniteLocalData g n) : Prop :=
  (∀ᶠ v in Filter.cofinite, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      (if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val else D.Φi v h (cpt (g.Qi v h).w s).val) = 1) ∧
  (∀ v h, ∃ (ω : _) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) ∧ IsUniformSplitFamily E) ∧
  ∀ v h, ∃ (ω : _) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) ∧ IsUniformInertFamily E
def FiniteLocalData.AgreeAtPlace₂ (D D' : FiniteLocalData g n) (v : (places k).V) : Prop := (∀ h, D.Φs v h = D'.Φs v h) ∧ ∀ h, D.Φi v h = D'.Φi v h
def FiniteLocalData.mix (P : Finset (places k).V) (D D' : FiniteLocalData g n) : FiniteLocalData g n :=
  ⟨fun v h => if v ∈ P then D.Φs v h else D'.Φs v h, fun v h => if v ∈ P then D.Φi v h else D'.Φi v h⟩
end hyb

def IsLamP {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (P : Finset (places k).V) (Λ : ConfigurationMeasure k) : Prop :=
  ∃ (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
    (∀ t, (g.Z r).Unr (Sg t) ∧ (g.Z r).InPoincareClosure (Sg t) ((g.Z r).P (slice g N r Φ M t)) ∧
      (g.Z r).IsWhittakerSpectralMeasure (Sg t) ((g.Z r).P (slice g N r Φ M t)) (ν t) (d t)) ∧
    ∑' t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P}, ν t.1 Set.univ < ⊤ ∧
    ∀ (m : ℕ) (π : Fin m → Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
      HasSum (fun t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P} => ∫ x, lift (Sg t.1) π F x * d t.1 x ∂ν t.1)
        (∫ t, F t * Λ.d π t ∂Λ.ν π)

abbrev B7 : Type := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k), Sys T Tw n gc g κ O → ℝ → ℕ → Prop
def ForLargeUniformSystems (B : B7) : Prop :=
  ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ n₀, ∀ n ≥ n₀, ∀ O, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁,
    ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, HasUniformLocalData S → M₀ < M → M < 2 * M₀ →
      ∀ r ∈ Finset.Icc 1 R, B k k' L K hS T gc g R n O κ Tw S M r

section conc
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def IsPt {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} (c : Cf (base T) r) (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k) : Prop :=
  IsSum S ∧ S.rank = r ∧ ∀ᶠ w in Filter.cofinite, (∀ a, ArtinGalois.Aut.Unr w (c.2.1 a).out.1.φ) ∧
    ∃ b, IsobaricHasSatakeParameter S w b ∧ ∀ j : ℕ, 0 < j → ps b j =
      ∑ a, ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t a * Complex.I * j)) * ps (roots (c.2.1 a).out.1 w) j

def IsConjugateTransport₂ {w w' : RamanujanSelberg.Pl k} {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf w') r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) : Prop :=
  ∃ (e : (LocalCorrespondence.lf w').K ≃+* (LocalCorrespondence.lf w).K) (Tr : σb.V ≃ₗ[ℂ] σ₂.V), Continuous e ∧
    (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
    ∀ (x : (LocalCorrespondence.lf w').G r) y, Tr (σb.π x y) = σ₂.π (Matrix.GeneralLinearGroup.map e.toRingHom x) (Tr y)

def MvC (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) : (places k).V → FiniteLocalData g n → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ := fun v D c t =>
  if h : (places k).split v then
    if hm : ∃ m : ℂ, ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
      IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) → IsUniformSplitFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ)))
    then Classical.choose hm else 0
  else
    if hm : ∃ m : ℂ, ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
      ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) → IsUniformInertFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
        hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ)))
    then Classical.choose hm else 0

def HasLocalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n) : Prop :=
  ∀ (c : Cf (base T) r) (t : Fin c.1 → ℝ), (∀ h : (places k).split v, ∃ m : ℂ, ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
      IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) → IsUniformSplitFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ)))) ∧
    ∀ h : ¬ (places k).split v, ∃ m : ℂ, ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
      ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) → IsUniformInertFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
        hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ)))
variable {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}
def DsT (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) : FiniteLocalData g n :=
  if h : ∃ D : FiniteLocalData g n, ∃ f, (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧
    (∀ᶠ v in Filter.cofinite, f v = 1) ∧ IsUniformPureDatum T Tw n gc g i f (S.Φf i μ) D.Φs D.Φi then h.choose else ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
end conc

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
  (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ)
abbrev LocalMeanFamily : Type := (places k).V → FiniteLocalData g n → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ
def LocalDensityChangeOfMeasure (Mv : LocalMeanFamily T g n r) : Prop :=
  (∀ v (D D' : FiniteLocalData g n), D.AgreeAtPlace₂ D' v → Mv v D = Mv v D') ∧ (∀ v (D : FiniteLocalData g n) c, Continuous (Mv v D c)) ∧
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) → ∀ Λ Λ' : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * D.Φ) M P Λ → IsLamP g _ r (S.Φa * D'.Φ) M P Λ' →
    ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * Mv v D' c t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Mv v D c t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def SinglePlaceFactorComparison (Mv : LocalMeanFamily T g n r) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) → HasLocalMean T g n r M v D → HasLocalMean T g n r M v D' →
    (∀ c, Continuous (Mv v D c) ∧ Continuous (Mv v D' c)) → ∀ Λ Λ' : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * D.Φ) M P Λ → IsLamP g _ r (S.Φa * D'.Φ) M P Λ' →
    ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * Mv v D' c t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Mv v D c t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def LocalMeanProductLimitWithData₂ (Mv : LocalMeanFamily T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop :=
  (∀ i μ, IsSupportedOffS T Tw n gc μ → (Ds i μ).IsAdmissibleLocalData₂ ∧ ∀ s, g.InAdelicSymmetricSpace s → S.Φf i μ s = (Ds i μ).Φ s) ∧
  ∃ A : Finset (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ, (∀ P c t, A P c t ≠ 0) ∧ (∀ P c, Continuous (A P c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P, ∀ t ∈ Kc,
        ‖(∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t‖ ≤ B) ∧
      ∀ (Λ : ConfigurationMeasure k) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
        Filter.Tendsto (fun P => ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t) * Λ.d c.2.1 t ∂Λ.ν c.2.1) Filter.atTop
          (nhds (∫ t, F t * E7 T Tw n gc R M i μ c t * Λ.d c.2.1 t ∂Λ.ν c.2.1))
def LocalMeanProductLimit₂ (Mv : LocalMeanFamily T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop :=
  (∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, HasLocalMean T g n r M v (Ds i μ) ∧ ∀ c, Continuous (Mv v (Ds i μ) c)) ∧
  ∃ A : Finset (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ, (∀ P c t, A P c t ≠ 0) ∧ (∀ P c, Continuous (A P c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P, ∀ t ∈ Kc,
        ‖(∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t‖ ≤ B) ∧
      ∀ (Λ : ConfigurationMeasure k) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
        Filter.Tendsto (fun P => ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t) * Λ.d c.2.1 t ∂Λ.ν c.2.1) Filter.atTop
          (nhds (∫ t, F t * E7 T Tw n gc R M i μ c t * Λ.d c.2.1 t ∂Λ.ν c.2.1))
def TruncatedMeasuresExist (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop :=
  ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' → ∀ P Q : Finset (places k).V,
    ∃ Λ : ConfigurationMeasure k, IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (Ds i' μ') (Ds i μ)).Φ) M Q Λ
def TrivialSliceIndependentOfData (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop := ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' →
  ∀ P : Finset (places k).V, (∀ v ∈ (W0 T Tw n gc).S, v ∈ P) → (∀ p ∈ μ.support, pl p ∈ P) → (∀ p ∈ μ'.support, pl p ∈ P) →
  ∀ Λ Λ' : ConfigurationMeasure k, IsLamP g _ r (S.Φa * (FiniteLocalData.mix P (Ds i' μ') (Ds i μ)).Φ) M P Λ → IsLamP g _ r (S.Φa * (Ds i' μ').Φ) M P Λ' →
  ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
    ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def TruncatedMeasureUnique₂ : Prop := ∀ (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (P : Finset (places k).V) (Λ Λ' : ConfigurationMeasure k),
  IsLamP g _ r (S.Φa * Φf) M P Λ → IsLamP g _ r (S.Φa * Φf) M P Λ' →
  ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
    ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def TruncatedMeasuresConverge₂ (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop := ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ Λ : ConfigurationMeasure k,
  IsLam g _ r (S.Φ i μ) M Λ → ∀ e > (0 : ℝ), ∃ P₀ : Finset (places k).V, ∀ P, P₀ ⊆ P → ∀ Λ₁ : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * (Ds i μ).Φ) M P Λ₁ → ∀ (c : Cf (base T) r) (G : (Fin c.1 → ℝ) → ℂ), Measurable G → (∀ t, ‖G t‖ ≤ 1) →
      ‖(∫ t, G t * Λ₁.d c.2.1 t ∂Λ₁.ν c.2.1) - ∫ t, G t * Λ.d c.2.1 t ∂Λ.ν c.2.1‖ ≤ e
def L7B : Prop := ∀ i i' μ μ' (Λ Λ' : ConfigurationMeasure k), IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' → IsLam g _ r (S.Φ i μ) M Λ →
  IsLam g _ r (S.Φ i' μ') M Λ' → ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
  ∫ t, F t * ((∏ a, eps Tw i' (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i' (mon T Tw n gc i' μ') c.2.1 (line M t)) *
      Λ.d c.2.1 t ∂Λ.ν c.2.1 =
    ∫ t, F t * ((∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)) *
      Λ'.d c.2.1 t ∂Λ'.ν c.2.1
end body


def TrEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) (r : ℕ) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r),
  ∃ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsConjugateTransport₂ σb σ₂ ∧ (σb.Generic → σ₂.Generic) ∧ (HasExponentsBelowHalf σb → HasExponentsBelowHalf σ₂) ∧
    ∀ σ₂' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsConjugateTransport₂ σb σ₂' → ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ),
      rankinSelbergGamma D τ σ₂ s = rankinSelbergGamma D τ σ₂' s

def DensityChangeOfMeasureHolds : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => SinglePlaceFactorComparison (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (MvC T g n r M)
def UniformLocalMeanProductLimit : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) (MvC T g n r M) (DsT S)
def UniformTruncatedMeasuresExist : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasuresExist (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsT S)
def UniformTruncatedMeasuresConverge : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasuresConverge₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsT S)
def TrivS7 : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TrivialSliceIndependentOfData (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsT S)
def UniformTruncatedMeasureUnique : Prop := ForLargeUniformSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasureUnique₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r)
def PlacewiseChainLimit₂ : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (Mv : LocalMeanFamily T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n),
    1 ≤ r → LocalDensityChangeOfMeasure (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Mv → LocalMeanProductLimitWithData₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Mv Ds → TruncatedMeasuresExist (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds → TruncatedMeasuresConverge₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds →
    TrivialSliceIndependentOfData (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds → TruncatedMeasureUnique₂ (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) → L7B (T := T) (gc := gc) (g := g) (R := R) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r)
def PerPlaceLocalIdentity : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  InertLocalIdentityUniform G m r' ∧ SplitLocalIdentityUniform G m r'
def XTrEx : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → TrEx
def LocalVariationOfPureSystems : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → PerPlaceLocalIdentity → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → TrEx → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod →
  PsiLoc → DensityChangeOfMeasureHolds
def UniformMeanLimitOfLocalIdentity : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → PerPlaceLocalIdentity → L6 → ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorsOverPlaces → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanContinuationBound → TrEx → TrMeas →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → ArtinGalois.DeligneLocalConstants.Loc → UniformLocalMeanProductLimit
def UniformTruncationExistsConverges : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → LamN → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → PsiLoc → TrMeas → UniformTruncatedMeasuresExist ∧ UniformTruncatedMeasuresConverge
def UniformTruncationUniqueOfInputs : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → MeasurableDensitySpectralMeasure → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → PsiLoc → TrivS7 ∧ UniformTruncatedMeasureUnique
def J : Prop := DensityChangeOfMeasureHolds → UniformLocalMeanProductLimit → UniformTruncatedMeasuresExist → UniformTruncatedMeasuresConverge → TrivS7 → UniformTruncatedMeasureUnique → UniformPureSystemEstimate
def UniformGeometricSideOfMoments : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → SatakeBoundAndDual → GeometricSideOfUniformSystems
def XSysEx : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → PsiLoc → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic →
  ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform → ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → AsaiContinuation → SysEx2
end ArtinGalois.AutomorphicHeckeAnalysis.L8
