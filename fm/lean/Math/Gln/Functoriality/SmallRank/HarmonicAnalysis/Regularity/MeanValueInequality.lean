import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.RapidDecay
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.MeasureLemmas
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.EmptyLevel
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S.PolynomialHeightBounds₂
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem shift {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] (ν : Measure H) [ν.IsMulLeftInvariant]
    {W : Set H} (hW : MeasurableSet W) (a : H) (g : H → ℝ≥0∞) :
    ∫⁻ z in W, g (a * z) ∂ν = ∫⁻ b in (fun b => a⁻¹ * b) ⁻¹' W, g b ∂ν := by
  have hm : MeasurableSet ((fun b => a⁻¹ * b) ⁻¹' W) := measurable_const_mul _ hW
  rw [← lintegral_indicator hW, ← lintegral_indicator hm]
  refine (lintegral_congr fun z => ?_).trans (lintegral_mul_left_eq_self (((fun b => a⁻¹ * b) ⁻¹' W).indicator g) a)
  by_cases h : z ∈ W
  · rw [indicator_of_mem h, indicator_of_mem (by simpa using h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]
variable {d : LatticeDatumChoices E n} {l : AlgebraicWeight₂ (A0 E n)} {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
  {μ : Measure (GC (n + 1))} {Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
  {zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
  {x' : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) → ℂ} {G : d.g.H → S.IxR l → ℂ}
theorem meas_S1 (rv : S.PointwiseEigenfunctionData d l J V μ Q zQ x' G) : Measurable (S1 G) :=
  Finset.measurable_sum _ fun p _ => (rv.cont p).measurable.enorm
theorem mean (hy : S.Hy d l J V μ Q zQ) (rv : S.PointwiseEigenfunctionData d l J V μ Q zQ x' G) (hx : ∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0) :
    ∃ (m : ℕ) (e : Fin m ≃ (A0 E n).I) (Kc : Set (GC (n + 1))) (c : ℝ≥0∞), IsCompact Kc ∧ c ≠ ⊤ ∧ ∀ a,
      S1 G a ≤ c * ∫⁻ y in Set.pi univ (fun _ => Kc), S1 G (a * PlacewiseFubini.placesProdFiniteEquiv d e (y, 1)) ∂(Measure.pi fun _ : Fin m => μ) := by
  have := hy.haar
  have i1 : SecondCountableTopology (GC (n + 1)) := SymplecticTransfer.glSecondCountable
  have hsf : SigmaFinite μ := inferInstance
  have hpl := fun i => place d μ i (hy.qz.1 i) (hx i) G (fun a p => rv.eig (Sum.inr (Sum.inl i)) a p)
  choose c ct hc using hpl
  let e : Fin (Fintype.card (A0 E n).I) ≃ (A0 E n).I := (Fintype.equivFin (A0 E n).I).symm
  let Kc : Set (GC (n + 1)) := ⋃ i, tsupport (Q i)
  have hK : IsCompact Kc := isCompact_iUnion fun i => (hy.qz.1 i).cs
  have ccn : (∑ i, c i) ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ct i
  have one : ∀ i a, S1 G a ≤ (∑ i, c i) * ∫⁻ x, S1 G (a * jP d i x) ∂μ.restrict Kc := fun i a =>
    (hc i a).trans (mul_le_mul' (Finset.single_le_sum (f := c) (fun _ _ => zero_le) (Finset.mem_univ i))
      (lintegral_mono_set (subset_iUnion (fun i => tsupport (Q i)) i)))
  refine ⟨_, e, Kc, (∑ i, c i) ^ Fintype.card (Fin (Fintype.card (A0 E n).I)), hK, ENNReal.pow_ne_top ccn, fun a => ?_⟩
  have hm : Measurable fun y : Fin (Fintype.card (A0 E n).I) → GC (n + 1) => S1 G (a * PlacewiseFubini.placesProdFiniteEquiv d e (y, 1)) :=
    (meas_S1 rv).comp (continuous_const.mul ((PlacewiseFubini.placesProdFiniteEquiv d e).continuous.comp
      (continuous_id.prodMk continuous_const))).measurable
  have t := UnitaryTraceFormula.PolynomialHeightBounds₂.marg (μ.restrict Kc) (1 : GC (n + 1)) _ hm ccn fun k y hy' => by
    simp only [tauH_update_eq_mul_jP d e y k hy', ← mul_assoc]
    exact (one (e k) _)
  rw [← Measure.restrict_pi_pi] at t
  have e1 : S1 G (a * PlacewiseFubini.placesProdFiniteEquiv d e (fun _ => 1, 1)) = S1 G a := by
    have : PlacewiseFubini.placesProdFiniteEquiv d e (fun _ => 1, 1) = 1 := map_one (PlacewiseFubini.placesProdFiniteEquiv d e)
    rw [this, mul_one]
  rwa [e1] at t
end S.PolynomialHeightBounds₂
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S.PolynomialHeightBounds₂
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
variable {d : LatticeDatumChoices E n} {l : AlgebraicWeight₂ (A0 E n)} {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
  {μ : Measure (GC (n + 1))} {Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
  {zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
  {x' : (V × Fin (n + 1)) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2))) → ℂ} {G : d.g.H → S.IxR l → ℂ}
theorem ht_one (b : d.g.H) : 1 ≤ S.htG d b := by
  have : 0 ≤ ∑ i, TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) b i := Finset.sum_nonneg fun i _ => TwistedTraceFormula.C.LevelDataPolygons.qv_apply_nonneg TwistedTraceFormula.C.deg2 b i
  show 1 ≤ 1 + _
  linarith
theorem ht_gam {γ : d.g.H} (hγ : γ ∈ d.g.Γ) (b : d.g.H) : S.htG d (γ * b) = S.htG d b := by
  have e : TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) (γ * b) = TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) b := TwistedTraceFormula.C.EmptyLevelBound.polygonVector_lattice_mul TwistedTraceFormula.C.deg2 hγ b
  exact congrArg (fun f : Fin ((n + 1) / 2) → ℝ => 1 + ∑ i, f i) e
theorem ht_meas : Measurable (S.htG d) := by
  have q := @TwistedTraceFormula.C.FundamentalDomainFolding.measurable_polygonVector (n + 1) E _ _ _ d.g.ms d.g.lg.toBorelSpace TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp q)
theorem core {P : Type} [Fintype P] (f : P → ℝ) (hf : ∀ p, 0 ≤ f p) {t Hh : ℝ} (M : ℕ) (t1 : 1 ≤ t) (tH : t ≤ Hh) :
    ∑ p, f p ≤ Hh ^ M * (1 + Fintype.card P * ((∑ p, f p ^ 2) / t ^ M)) := by
  set s := ∑ p, f p
  set q := ∑ p, f p ^ 2
  have q0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => by positivity
  have c1 : s ^ 2 ≤ Fintype.card P * q := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa [Finset.card_univ] using this
  have tp : 0 < t ^ M := by positivity
  have H1 : 1 ≤ Hh ^ M := one_le_pow₀ (t1.trans tH)
  have tH' : t ^ M ≤ Hh ^ M := pow_le_pow_left₀ (by linarith) tH M
  have w0 : 0 ≤ q / t ^ M := by positivity
  have e : q = q / t ^ M * t ^ M := by field_simp
  have c2 : q ≤ q / t ^ M * Hh ^ M := by
    conv_lhs => rw [e]
    exact mul_le_mul_of_nonneg_left tH' w0
  have P0 : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
  have c3 : (Fintype.card P : ℝ) * q ≤ Fintype.card P * (q / t ^ M * Hh ^ M) := mul_le_mul_of_nonneg_left c2 P0
  nlinarith [sq_nonneg (s - 1)]
theorem S1_eq (G : d.g.H → S.IxR l → ℂ) (b : d.g.H) : S1 G b = ENNReal.ofReal (∑ p, ‖G b p‖) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact Finset.sum_congr rfl fun p _ => (ofReal_norm _).symm
theorem S1_j2 (rv : S.PointwiseEigenfunctionData d l J V μ Q zQ x' G) {y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))} (hy : y ∈ CompactIdempotent.K1 J) (b : d.g.H) :
    S1 G (b * d.g.j2 y) = S1 G b := by
  have := rv.jinv (e0 E (n + 1) y) (CompactIdempotent.mem_K1 J |>.1 hy) b
  rw [ContinuousMulEquiv.symm_apply_apply] at this
  unfold S1
  rw [this]
set_option maxHeartbeats 3200000 in
theorem bound (hy : S.Hy d l J V μ Q zQ) (rv : S.PointwiseEigenfunctionData d l J V μ Q zQ x' G) (hx : ∀ i, x' (Sum.inr (Sum.inl i)) ≠ 0)
    {Ωf : Set (UnitaryConverseTheorem.GLFiniteAdeles E (n + 1))} (hf : IsCompact Ωf) : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), a.2 ∈ Ωf → S1 G a ≤ ENNReal.ofReal (C * UnitaryConverseTheorem.hI a ^ k) := by
  obtain ⟨m, e, Kc, c, hK, ct, hmean⟩ := mean hy rv hx
  have := hy.haar
  have i1 : SecondCountableTopology (GC (n + 1)) := SymplecticTransfer.glSecondCountable
  have := d.lgF
  have := d.hf
  have hp : (Measure.pi fun _ : Fin m => μ).IsHaarMeasure := Measure.pi.isHaarMeasure _
  obtain ⟨r, rt, hr⟩ := UnitaryTraceFormula.PolynomialHeightBounds₂.transfer (Measure.pi fun _ : Fin m => μ) d.μf d.g.μ (PlacewiseFubini.placesProdFiniteEquiv d e)
  set τ := PlacewiseFubini.placesProdFiniteEquiv d e
  set KK : Set (Fin m → GC (n + 1)) := Set.pi univ fun _ => Kc
  have hKK : IsCompact KK := isCompact_univ_pi fun _ => hK
  have mKK : MeasurableSet KK := hKK.isClosed.measurableSet
  set U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := ((CompactIdempotent.K1 J : Subgroup (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))))
  have hUo : IsOpen U := CompactIdempotent.K1_open J hy.lev
  have hUc : IsCompact U := CompactIdempotent.K1_compact J hy.lev
  have mU : MeasurableSet U := hUo.measurableSet
  set Ωc : Set d.g.H := τ '' (KK ×ˢ U)
  have hΩ : IsCompact Ωc := (hKK.prod hUc).image τ.continuous
  have mΩ : MeasurableSet Ωc := hΩ.isClosed.measurableSet
  obtain ⟨c1, r1, c10, hc1⟩ := UnitaryTraceFormula.PolynomialHeightBounds₂.cnt (Nat.succ_pos n) d.hS (Real.log_pos one_lt_two) hΩ hf
  obtain ⟨c2, c20, hc2⟩ := UnitaryTraceFormula.PolynomialHeightBounds₂.ht_bd (by omega : 1 ≤ n + 1) hΩ hf
  obtain ⟨M, hint, -⟩ := rv.grow
  set Wr : d.g.H → ℝ := fun b => 1 + Fintype.card (S.IxR l) * ((∑ p, ‖G b p‖ ^ 2) / S.htG d b ^ M) with hWr
  have mq : Measurable fun b : d.g.H => ∑ p, ‖G b p‖ ^ 2 :=
    Finset.measurable_sum _ fun p _ => ((rv.cont p).norm.pow 2).measurable
  have mW : Measurable fun b => ENNReal.ofReal (Wr b) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul (mq.div (ht_meas.pow_const M))))
  have hfin : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by simpa using d.g.vol⟩
  have iW : Integrable Wr (d.g.μ.restrict d.g.D) := (integrable_const 1).add (hint.const_mul _)
  set Rc := ∫⁻ b in d.g.D, ENNReal.ofReal (Wr b) ∂d.g.μ
  have hRc : Rc ≠ ⊤ := iW.lintegral_lt_top.ne
  set v := d.μf U
  have v0 : v ≠ 0 := (hUo.measure_pos d.μf ⟨1, one_mem _⟩).ne'
  have vt : v ≠ ⊤ := hUc.measure_lt_top.ne
  have K0t : v⁻¹ * (c * (r * Rc)) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 v0)
    (ENNReal.mul_ne_top ct (ENNReal.mul_ne_top rt hRc))
  refine ⟨(v⁻¹ * (c * (r * Rc))).toReal * (c1 * (c2 + 1) ^ M), r1 + M, mul_nonneg ENNReal.toReal_nonneg (mul_nonneg c10 (pow_nonneg (by linarith) M)), fun a ha => ?_⟩
  have h1 := UnitaryTraceFormula.PolynomialHeightBounds₂.hI_ge a
  set Hh : ℝ := (c2 + 1) * UnitaryConverseTheorem.hI a with hHh
  have H0 : 0 ≤ Hh := mul_nonneg (by linarith) (by linarith)
  set A : Set d.g.H := (fun b => a⁻¹ * b) ⁻¹' Ωc
  have mA : MeasurableSet A := measurable_const_mul _ mΩ
  have gm : Measurable fun z : d.g.H => S1 G (a * z) := (meas_S1 rv).comp (measurable_const_mul _)
  have inner : ∀ x, ∫⁻ y in U, S1 G (a * τ (x, y)) ∂d.μf = S1 G (a * τ (x, 1)) * v := fun x => by
    rw [setLIntegral_congr_fun mU (g := fun _ => S1 G (a * τ (x, 1))) fun y hy' => by
      have e1 : τ (x, y) = τ (x, 1) * d.g.j2 y := by
        rw [← tau_j2 d e, ← map_mul]
        simp
      show S1 G (a * τ (x, y)) = _
      rw [e1, ← mul_assoc]
      exact S1_j2 rv hy' _, setLIntegral_const]
  have hh := hr (fun z => S1 G (a * z)) KK U gm mKK mU
  simp only [inner] at hh
  rw [lintegral_mul_const' _ _ vt, shift d.g.μ mΩ a] at hh
  have e3 : ∫⁻ b in A, S1 G b ∂d.g.μ ≤ ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) * (ENNReal.ofReal (Hh ^ M) * Rc) := by
    refine UnitaryTraceFormula.PolynomialHeightBounds₂.unfold d.g.hD mA (S1 G) _ mW (fun γ hγ b => ?_) (fun b => ?_) (fun γ hγ b hb => ?_)
    · unfold S1
      rw [rv.linv γ hγ b]
    · have ee : {γ : d.g.Γ | γ.1 * b ∈ A} = {γ : SimpleTraceFormula.Gam E (n + 1) (Real.log 2) | a⁻¹ * γ.1 * b ∈ Ωc} := by
        ext γ
        show a⁻¹ * (γ.1 * b) ∈ Ωc ↔ a⁻¹ * γ.1 * b ∈ Ωc
        rw [mul_assoc]
      rw [ee]
      obtain ⟨g1, g2⟩ := hc1 a ha b
      refine ⟨g1, ?_⟩
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal g2
    · have hz : a⁻¹ * (γ * b) ∈ Ωc := hb
      have t1 := hc2 a ha _ hz
      have ez : a * (a⁻¹ * (γ * b)) = γ * b := by group
      rw [ez] at t1
      have t2 : S.htG d b ≤ Hh := by
        rw [← ht_gam hγ b]
        have : (1 : ℝ) + ∑ i, TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) (γ * b) i ≤ c2 * UnitaryConverseTheorem.hI a := t1
        show (1 : ℝ) + ∑ i, TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) (γ * b) i ≤ _
        nlinarith
      rw [S1_eq, ← ENNReal.ofReal_mul (pow_nonneg H0 M)]
      exact ENNReal.ofReal_le_ofReal (core (fun p => ‖G b p‖) (fun _ => norm_nonneg _) M (ht_one b) t2)
  have step : v * S1 G a ≤ c * (r * (ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) * (ENNReal.ofReal (Hh ^ M) * Rc))) := by
    calc v * S1 G a ≤ v * (c * ∫⁻ y in KK, S1 G (a * τ (y, 1)) ∂(Measure.pi fun _ : Fin m => μ)) := by
          gcongr
          exact hmean a
      _ = c * ((∫⁻ y in KK, S1 G (a * τ (y, 1)) ∂(Measure.pi fun _ : Fin m => μ)) * v) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (hh.trans (mul_le_mul' le_rfl e3))
  have fin : S1 G a ≤ (v⁻¹ * (c * (r * Rc))) * (ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) * ENNReal.ofReal (Hh ^ M)) := by
    have : S1 G a = v⁻¹ * (v * S1 G a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel v0 vt, one_mul]
    rw [this]
    refine (mul_le_mul_right step _).trans (le_of_eq ?_)
    ring
  refine fin.trans (le_of_eq ?_)
  have e6 : (v⁻¹ * (c * (r * Rc))) = ENNReal.ofReal (v⁻¹ * (c * (r * Rc))).toReal := (ENNReal.ofReal_toReal K0t).symm
  conv_lhs => rw [e6, ← ENNReal.ofReal_mul (mul_nonneg c10 (pow_nonneg (by linarith) r1)), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  rw [hHh, mul_pow, pow_add]
  ring
end S.PolynomialHeightBounds₂
theorem S.regM : S.EigencochainModerateGrowth := by
  intro E _ _ n d l J V μ Q zQ x' G hy rv hx p Ω hΩ
  obtain ⟨C, k, C0, h⟩ := PolynomialHeightBounds₂.bound hy rv hx hΩ
  refine ⟨C, k, fun a ha => ?_⟩
  have e := (PolynomialHeightBounds₂.le_S1 G a p).trans (h a ha)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg C0 (by
    have := UnitaryTraceFormula.PolynomialHeightBounds₂.hI_ge a; positivity))] at e
  rw [Real.rpow_natCast]
  exact e
end TwistedTraceFormula
end
end
