import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def E7 {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) {r : ℕ} (c : Cf (base T) r) (t : Fin c.1 → ℝ) : ℂ :=
  (∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)


section hyb
variable {k : Fld} [NumberField k] [IsCMField k]
structure FreeLocalData (g : GlobalChoices k) (n : ℕ) where
  Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ
  Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ
variable {g : GlobalChoices k} {n : ℕ}
def FreeLocalData.Φ (D : FreeLocalData g n) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ := ∏ᶠ v, if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val
  else D.Φi v h (cpt (g.Qi v h).w s).val
def FreeLocalData.IsAdmissibleTestFamily (D : FreeLocalData g n) : Prop :=
  (∀ᶠ v in Filter.cofinite, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      (if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val else D.Φi v h (cpt (g.Qi v h).w s).val) = 1) ∧
  (∀ v h, ∃ (ω : _) (_ : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h)) ∧
  ∀ v h, ∃ (ω : _) (_ : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h)
def FreeLocalData.AgreeAtPlace (D D' : FreeLocalData g n) (v : (places k).V) : Prop := (∀ h, D.Φs v h = D'.Φs v h) ∧ ∀ h, D.Φi v h = D'.Φi v h
def FreeLocalData.mix (P : Finset (places k).V) (D D' : FreeLocalData g n) : FreeLocalData g n :=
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
def InDensityFactorSetting (B : B7) : Prop :=
  ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ n₀, ∀ n ≥ n₀, ∀ O, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁,
    ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ →
      ∀ r ∈ Finset.Icc 1 R, B k k' L K hS T gc g R n O κ Tw S M r

section body
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
  (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ)
abbrev LocalMeanFunctions : Type := (places k).V → FreeLocalData g n → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ
def LocalDensityChangeOfMeasure (Mv : LocalMeanFunctions T g n r) : Prop :=
  (∀ v (D D' : FreeLocalData g n), D.AgreeAtPlace D' v → Mv v D = Mv v D') ∧ (∀ v (D : FreeLocalData g n) c, Continuous (Mv v D c)) ∧
  ∀ (P : Finset (places k).V) v (D D' : FreeLocalData g n), v ∈ P → D.IsAdmissibleTestFamily → D'.IsAdmissibleTestFamily → (∀ w ≠ v, D.AgreeAtPlace D' w) → ∀ Λ Λ' : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * D.Φ) M P Λ → IsLamP g _ r (S.Φa * D'.Φ) M P Λ' →
    ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * Mv v D' c t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Mv v D c t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def LocalDensityContinuityBound (Mv : LocalMeanFunctions T g n r) : Prop :=
  (∀ v (D : FreeLocalData g n) c, Continuous (Mv v D c)) ∧
  ∀ (P : Finset (places k).V) v (D D' : FreeLocalData g n), v ∈ P → D.IsAdmissibleTestFamily → D'.IsAdmissibleTestFamily → (∀ w ≠ v, D.AgreeAtPlace D' w) → ∀ Λ Λ' : ConfigurationMeasure k,
    IsLamP g _ r (S.Φa * D.Φ) M P Λ → IsLamP g _ r (S.Φa * D'.Φ) M P Λ' →
    ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * Mv v D' c t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Mv v D c t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def LocalMeanProductLimitWithData (Mv : LocalMeanFunctions T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FreeLocalData g n) : Prop :=
  (∀ i μ, IsSupportedOffS T Tw n gc μ → (Ds i μ).IsAdmissibleTestFamily ∧ ∀ s, g.InAdelicSymmetricSpace s → S.Φf i μ s = (Ds i μ).Φ s) ∧
  ∃ A : Finset (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ, (∀ P c t, A P c t ≠ 0) ∧ (∀ P c, Continuous (A P c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P, ∀ t ∈ Kc,
        ‖(∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t‖ ≤ B) ∧
      ∀ (Λ : ConfigurationMeasure k) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
        Filter.Tendsto (fun P => ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t) * Λ.d c.2.1 t ∂Λ.ν c.2.1) Filter.atTop
          (nhds (∫ t, F t * E7 T Tw n gc R M i μ c t * Λ.d c.2.1 t ∂Λ.ν c.2.1))
def LocalMeanProductLimit (Mv : LocalMeanFunctions T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FreeLocalData g n) : Prop :=
  ∃ A : Finset (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ, (∀ P c t, A P c t ≠ 0) ∧ (∀ P c, Continuous (A P c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P, ∀ t ∈ Kc,
        ‖(∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t‖ ≤ B) ∧
      ∀ (Λ : ConfigurationMeasure k) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
        Filter.Tendsto (fun P => ∫ t, F t * ((∏ v ∈ P, Mv v (Ds i μ) c t) / A P c t) * Λ.d c.2.1 t ∂Λ.ν c.2.1) Filter.atTop
          (nhds (∫ t, F t * E7 T Tw n gc R M i μ c t * Λ.d c.2.1 t ∂Λ.ν c.2.1))
def TruncatedMeasuresExist (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FreeLocalData g n) : Prop :=
  ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' → ∀ P Q : Finset (places k).V,
    ∃ Λ : ConfigurationMeasure k, IsLamP g _ r (S.Φa * (FreeLocalData.mix P (Ds i' μ') (Ds i μ)).Φ) M Q Λ
def TrivialSliceHybridInvariance (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FreeLocalData g n) : Prop := ∀ i μ i' μ', IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' →
  ∀ P : Finset (places k).V, (∀ v ∈ (W0 T Tw n gc).S, v ∈ P) → (∀ p ∈ μ.support, pl p ∈ P) → (∀ p ∈ μ'.support, pl p ∈ P) →
  ∀ Λ Λ' : ConfigurationMeasure k, IsLamP g _ r (S.Φa * (FreeLocalData.mix P (Ds i' μ') (Ds i μ)).Φ) M P Λ → IsLamP g _ r (S.Φa * (Ds i' μ').Φ) M P Λ' →
  ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
    ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def TruncatedMeasureUnique : Prop := ∀ (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (P : Finset (places k).V) (Λ Λ' : ConfigurationMeasure k),
  IsLamP g _ r (S.Φa * Φf) M P Λ → IsLamP g _ r (S.Φa * Φf) M P Λ' →
  ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
    ∫ t, F t * Λ.d c.2.1 t ∂Λ.ν c.2.1 = ∫ t, F t * Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def TruncatedMeasuresConverge (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FreeLocalData g n) : Prop := ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ Λ : ConfigurationMeasure k,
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

section conc
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def IsPt {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} (c : Cf (base T) r) (t : Fin c.1 → ℝ) (S : RamanujanSelberg.RealIsobaricSum k) : Prop :=
  IsSum S ∧ S.rank = r ∧ ∀ᶠ w in Filter.cofinite, (∀ a, ArtinGalois.Aut.Unr w (c.2.1 a).out.1.φ) ∧
    ∃ b, IsobaricHasSatakeParameter S w b ∧ ∀ j : ℕ, 0 < j → ps b j =
      ∑ a, ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t a * Complex.I * j)) * ps (roots (c.2.1 a).out.1 w) j

def IsConjugateTransport {w w' : RamanujanSelberg.Pl k} {r : ℕ} (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf w') r) (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) : Prop :=
  ∃ (e : (LocalCorrespondence.lf w').K ≃+* (LocalCorrespondence.lf w).K) (Tr : σb.V ≃ₗ[ℂ] σ₂.V), Continuous e ∧
    (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
    ∀ (x : (LocalCorrespondence.lf w').G r) y, Tr (σb.π x y) = σ₂.π (Matrix.GeneralLinearGroup.map e.toRingHom x) (Tr y)

def MvC (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) : LocalMeanFunctions T g n r := fun v D c t =>
  if h : (places k).split v then
    if hm : ∃ m : ℂ, ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
      IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport σb σ₂ →
      ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ)))
    then Classical.choose hm else 0
  else
    if hm : ∃ m : ℂ, ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
      ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
        hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ)))
    then Classical.choose hm else 0

variable {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}
def DsT (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) : FreeLocalData g n :=
  if h : IsSupportedOffS T Tw n gc μ then
    ⟨Classical.choose (Classical.choose_spec (S.pure i μ h)).2.2,
      Classical.choose (Classical.choose_spec (Classical.choose_spec (S.pure i μ h)).2.2)⟩
  else ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩
end conc

def TrEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (w : RamanujanSelberg.Pl k) (r : ℕ) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf w)) r),
  ∃ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsConjugateTransport σb σ₂ ∧ (σb.Generic → σ₂.Generic) ∧ (HasExponentsBelowHalf σb → HasExponentsBelowHalf σ₂) ∧
    ∀ σ₂' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r, IsConjugateTransport σb σ₂' → ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (m : ℕ) (τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m) (s : ℂ),
      rankinSelbergGamma D τ σ₂ s = rankinSelbergGamma D τ σ₂' s

def DensityChangeOfMeasureHolds : Prop := InDensityFactorSetting fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalDensityContinuityBound (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (MvC T g n r M)
def LocalMeanProductLimitClaim : Prop := InDensityFactorSetting fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => LocalMeanProductLimit (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) (MvC T g n r M) (DsT S)
def TruncatedMeasuresExistClaim : Prop := InDensityFactorSetting fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasuresExist (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsT S)
def TruncatedMeasuresConvergeClaim : Prop := InDensityFactorSetting fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasuresConverge (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsT S)
def TrivS7 : Prop := InDensityFactorSetting fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TrivialSliceHybridInvariance (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) (DsT S)
def TruncatedMeasureUniqueClaim : Prop := InDensityFactorSetting fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => TruncatedMeasureUnique (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r)
def PlacewiseChainLimit : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
    (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ) (Mv : LocalMeanFunctions T g n r) (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FreeLocalData g n),
    1 ≤ r → LocalDensityChangeOfMeasure (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Mv → LocalMeanProductLimitWithData (T := T) (gc := gc) (g := g) (R := R) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Mv Ds → TruncatedMeasuresExist (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds → TruncatedMeasuresConverge (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds →
    TrivialSliceHybridInvariance (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) Ds → TruncatedMeasureUnique (T := T) (gc := gc) (g := g) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r) → L7B (T := T) (gc := gc) (g := g) (R := R) (n := n) (O := O) (κ := κ) (Tw := Tw) (S := S) (M := M) (r := r)
def XTrEx : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → TrMeas → TrEx
def DensityChangeOfMeasureOfSlices : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds → SliceN' → SMa' → SMk → TrMeas → TrEx → DensityChangeOfMeasureHolds
def XNorm7 : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds → L6 → TrEx → TrMeas → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → LocalMeanProductLimitClaim
def TruncatedMeasuresExistOfSlices : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → TruncatedMeasuresExistClaim
def XTail7 : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → TruncatedMeasuresConvergeClaim
def XTrivS7 : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → SMk → TrMeas → TrivS7
def XTriv7 : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SliceN' → SMa' → SMk → TrMeas → TruncatedMeasureUniqueClaim
def J : Prop := XTrEx → DensityChangeOfMeasureOfSlices → XNorm7 → TruncatedMeasuresExistOfSlices → XTail7 → XTrivS7 → XTriv7 → ArtinGalois.BaseChangeLemmaOfInputs.SpectralMeasureLemmaOfSlices
end ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData
