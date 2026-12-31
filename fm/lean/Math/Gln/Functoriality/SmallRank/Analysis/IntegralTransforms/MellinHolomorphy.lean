import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped NNReal ComplexOrder
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Real (pi_pos)
section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {L : X → ℝ} {ω : X → ℂ}
def MellinIntegral (μ : Measure X) (L : X → ℝ) (ω : X → ℂ) (s : ℂ) : ℂ := ∫ t, ω t * (L t : ℂ) ^ s ∂μ
def MellinIntegrable (μ : Measure X) (L : X → ℝ) (ω : X → ℂ) (s : ℂ) : Prop := Integrable (fun t => ω t * (L t : ℂ) ^ s) μ
theorem continuous_ofReal_cpow_of_pos (c : Continuous L) (p : ∀ t, 0 < L t) (s : ℂ) : Continuous fun t => (L t : ℂ) ^ s :=
  (Complex.continuous_ofReal.comp c).cpow continuous_const fun t => Complex.ofReal_mem_slitPlane.2 (p t)
theorem norm_ofReal_cpow_eq_rpow_re_of_pos (p : ∀ t, 0 < L t) (s : ℂ) (t) : ‖(L t : ℂ) ^ s‖ = L t ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos (p t) s
theorem rpow_le_rpow_add_rpow₂ {y a b c : ℝ} (p : 0 < y) (h : a ≤ c) (h' : c ≤ b) : y ^ c ≤ y ^ a + y ^ b := by
  rcases le_total y 1 with l | l
  · exact (Real.rpow_le_rpow_of_exponent_ge p l h).trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos p _).le)
  · exact (Real.rpow_le_rpow_of_exponent_le l h').trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos p _).le)
theorem differentiableOn_mellin_halfPlane (c : Continuous L) (p : ∀ t, 0 < L t) (m : Measurable ω) {a : ℝ} (h : ∀ σ : ℝ, a < σ → MellinIntegrable μ L ω σ) :
    DifferentiableOn ℂ (MellinIntegral μ L ω) {s | a < s.re} := by
  refine holo_int (isOpen_lt continuous_const Complex.continuous_re) (fun t => (Differentiable.const_mul
    (differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 (p t).ne'))) _).differentiableOn)
    (fun s _ => (m.mul (continuous_ofReal_cpow_of_pos c p s).measurable).aestronglyMeasurable) fun s hs => ?_
  have hs : a < s.re := hs
  refine ⟨_, (h ((a + s.re) / 2) (by linarith)).norm.add (h (s.re + 1) (by linarith)).norm,
    {z | (a + s.re) / 2 < z.re ∧ z.re < s.re + 1}, ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨by show _ < s.re; linarith, by show s.re < _; linarith⟩,
    .of_forall fun t z hz => ?_⟩
  simp only [Pi.add_apply, norm_mul, norm_ofReal_cpow_eq_rpow_re_of_pos p, ← mul_add, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_add_rpow₂ (p t) hz.1.le hz.2.le) (norm_nonneg _)
theorem mellinIntegrable_of_hasCompactSupport [IsFiniteMeasureOnCompacts μ] (c : Continuous L) (p : ∀ t, 0 < L t) (m : Continuous ω)
    (k : HasCompactSupport ω) (s) : MellinIntegrable μ L ω s := (m.mul (continuous_ofReal_cpow_of_pos c p s)).integrable_of_hasCompactSupport k.mul_right
theorem differentiable_mellin_of_hasCompactSupport [IsFiniteMeasureOnCompacts μ] (c : Continuous L) (p : ∀ t, 0 < L t) (m : Continuous ω)
    (k : HasCompactSupport ω) : Differentiable ℂ (MellinIntegral μ L ω) := fun s =>
  (differentiableOn_mellin_halfPlane c p m.measurable (a := s.re - 1) fun σ _ => mellinIntegrable_of_hasCompactSupport c p m k σ).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (sub_one_lt s.re))
theorem int_ne [μ.IsOpenPosMeasure] {f g : X → ℂ} (fc : Continuous f) (i : Integrable (fun t => f t * g t) μ)
    {x₀} (h0 : f x₀ ≠ 0) (h : ∀ t, f t ≠ 0 → 0 ≤ f t ∧ 0 < (g t).re) : ∫ t, f t * g t ∂μ ≠ 0 := fun z => by
  have e : ∀ t, f t ≠ 0 → 0 < (f t * g t).re := fun t e => by
    obtain ⟨a, b⟩ := Complex.le_def.1 (h t e).1
    rw [Complex.mul_re, ← b, Complex.zero_im, zero_mul, sub_zero]
    exact mul_pos (a.lt_of_ne fun z => e (Complex.ext z.symm b.symm)) (h t e).2
  have := (integral_pos_iff_support_of_nonneg (μ := μ) (f := fun t => (f t * g t).re) (fun t => by
    by_cases z : f t = 0
    · simp [z]
    · exact (e t z).le) i.re).2 (((isOpen_ne_fun fc continuous_const).measure_pos μ ⟨x₀, h0⟩).trans_le
      (measure_mono fun t z => (e t z).ne'))
  rw [show (∫ t, (f t * g t).re ∂μ) = _ from integral_re i, z] at this
  simp at this
theorem int_fac {ι : Type} [Fintype ι] [Nonempty X] [SecondCountableTopology X] [SigmaFinite μ] [μ.IsOpenPosMeasure] {f : ι → X → ℂ}
    (c : ∀ i, Continuous (f i)) (h : Integrable (fun x : ι → X => ∏ i, f i (x i)) (Measure.pi fun _ => μ)) (v : ι)
    (n0 : ∀ i, i ≠ v → f i ≠ 0) : Integrable (f v) μ := by
  classical
  by_contra z
  have e := integral_fintype_prod_eq_prod (μ := fun _ : ι => μ) fun i x => ‖f i x‖
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (integral_undef fun a => z ((integrable_norm_iff (c v).aestronglyMeasurable).1 a)),
    integral_eq_zero_iff_of_nonneg (fun x => Finset.prod_nonneg fun i _ => norm_nonneg _) (by simpa using h.norm),
    Continuous.ae_eq_iff_eq (f := fun x : ι → X => ∏ i, ‖f i (x i)‖) _ (continuous_finsetProd _ fun i _ => ((c i).comp (continuous_apply i)).norm) continuous_zero] at e
  choose! y hy using fun i hi => Function.ne_iff.1 (n0 i hi)
  refine z ((integrable_zero _ _ _).congr (.of_forall fun t => Eq.symm ?_))
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (congrFun e (Function.update y v t))
  by_cases a : i = v
  · subst a; simpa using hi
  · exact absurd (by simpa [a] using hi) (hy i a)
end
def Hol (x : ℂ) (M : ℂ → ℂ) : Prop := ∃ p q : ℂ → ℂ, DifferentiableOn ℂ p {s | x.re - 1 < s.re} ∧
  DifferentiableOn ℂ q {s | x.re - 1 < s.re} ∧ q x ≠ 0 ∧ ∀ᶠ s in lR, M s * q s = p s
variable {x : ℂ} {M M' : ℂ → ℂ}
theorem Hol.congr (h : Hol x M) (e : ∀ᶠ s in lR, M' s = M s) : Hol x M' :=
  let ⟨p, q, a, b, c, d⟩ := h; ⟨p, q, a, b, c, (d.and e).mono fun s z => by rw [z.2, z.1]⟩
theorem hol_of (h : DifferentiableOn ℂ M {s | x.re - 1 < s.re}) : Hol x M :=
  ⟨M, 1, h, differentiableOn_const 1, one_ne_zero, by simp⟩
theorem Hol.mul (h : Hol x M) (h' : Hol x M') : Hol x fun s => M s * M' s :=
  let ⟨p, q, a, b, c, d⟩ := h; let ⟨p', q', a', b', c', d'⟩ := h'
  ⟨p * p', q * q', a.mul a', b.mul b', mul_ne_zero c c', (d.and d').mono fun s z => by
    simp only [Pi.mul_apply, ← z.1, ← z.2]; ring⟩
theorem Hol.add (h : Hol x M) (h' : Hol x M') : Hol x fun s => M s + M' s :=
  let ⟨p, q, a, b, c, d⟩ := h; let ⟨p', q', a', b', c', d'⟩ := h'
  ⟨p * q' + p' * q, q * q', (a.mul b').add (a'.mul b), b.mul b', mul_ne_zero c c', (d.and d').mono fun s z => by
    simp only [Pi.mul_apply, Pi.add_apply, ← z.1, ← z.2]; ring⟩
theorem hol_const (c : ℂ) : Hol x fun _ => c := hol_of (differentiableOn_const c)
theorem Hol.prod {ι : Type} {S : Finset ι} {M : ι → ℂ → ℂ} (h : ∀ i ∈ S, Hol x (M i)) : Hol x fun s => ∏ i ∈ S, M i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hol_const 1
  | insert i S hi ih =>
    simpa [Finset.prod_insert hi] using (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem lR_add (a : ℂ) : Tendsto (· + a) lR lR := tendsto_comap_iff.2 (by
  simpa [Function.comp_def] using tendsto_atTop_add_const_right lR a.re tendsto_comap)
theorem Hol.shift (a : ℂ) (h : Hol (x + a) M) : Hol x fun s => M (s + a) := by
  obtain ⟨p, q, c, d, e, f⟩ := h
  have m : MapsTo (· + a) {s : ℂ | x.re - 1 < s.re} {s | (x + a).re - 1 < s.re} := fun s hs => by
    simp only [mem_ofPred_eq, Complex.add_re] at hs ⊢; linarith
  exact ⟨_, _, c.comp (by fun_prop) m, d.comp (by fun_prop) m, e, (lR_add a).eventually f⟩
theorem hol_div {p q : ℂ → ℂ} (a : Differentiable ℂ p) (b : Differentiable ℂ q) (c : q x ≠ 0) (d : ∀ᶠ s in lR, M s * q s = p s) :
    Hol x M := ⟨p, q, a.differentiableOn, b.differentiableOn, c, d⟩
theorem hol_end {a b r : ℂ → ℂ} (h : Hol x M) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hr : Differentiable ℂ r)
    (b0 : b ≠ 0) (r0 : r x ≠ 0) (e : ∀ᶠ s in lR, a s * M s = r s * b s) : ¬ 0 < meromorphicOrderAt (a / b) x := fun o => by
  obtain ⟨p, q, c, d, q0, f⟩ := h
  have U : IsOpen {s : ℂ | x.re - 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have xU : x ∈ {s : ℂ | x.re - 1 < s.re} := sub_one_lt x.re
  obtain ⟨y, hy⟩ := ev_lR.1 (e.and f)
  have k := ((ha.differentiableOn.mul c).analyticOnNhd U).eqOn_of_preconnected_of_eventuallyEq
    (((hr.differentiableOn.mul d).mul hb.differentiableOn).analyticOnNhd U) (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (max y x.re + 1 : ℝ)) (by simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith [le_max_right y x.re]) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show y < Complex.re ((max y x.re + 1 : ℝ) : ℂ) by simp only [Complex.ofReal_re]; linarith [le_max_left y x.re])] with s hs
      simp only [Pi.mul_apply, ← (hy s hs).2]; linear_combination q s * (hy s hs).1)
  have t1 := (tendsto_zero_of_meromorphicOrderAt_pos o).mul
    ((c.continuousOn.continuousAt (U.mem_nhds xU)).tendsto.mono_left nhdsWithin_le_nhds)
  have t2 := ((hr.continuous.continuousAt.mul (d.continuousOn.continuousAt (U.mem_nhds xU))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {x}ᶜ)))
  refine mul_ne_zero r0 q0 ((tendsto_nhds_unique_of_eventuallyEq t2 t1 ?_).trans (zero_mul _))
  filter_upwards [C4.ev_ne hb b0 x, nhdsWithin_le_nhds (U.mem_nhds xU)] with s z hs
  have := k hs
  simp only [Pi.mul_apply, Pi.div_apply] at this ⊢
  field_simp; linear_combination -this
theorem measurable_GB {μ : ℝ} {h : ℝ → ℝ} (c : Continuous h) : Measurable (GammaWeightedTransform μ h) :=
  (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
    (f := fun z : ℝ × ℝ => gam μ z.2 * h (2 * Real.pi * z.1 / z.2)) (Measurable.stronglyMeasurable
      ((by unfold gam; fun_prop : Measurable fun z : ℝ × ℝ => gam μ z.2).mul (c.measurable.comp (by fun_prop))))).measurable
theorem hol_mellin_of_hol_mellin_mul_besselKernel {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {η : Measure X} {L : X → ℝ} {ω : X → ℂ}
    (c : Continuous L) (p : ∀ t, 0 < L t) (m : Measurable ω) (i : ∀ᶠ s in lR, MellinIntegrable η L ω s) {μ : ℝ} (hμ : 0 < μ)
    (H : ∀ l > (0 : ℝ), Hol x (MellinIntegral η L fun t => ω t * GammaWeightedTransform μ (fun τ => Real.exp (-(l * τ))) (L t))) : Hol x (MellinIntegral η L ω) := by
  have mm : ∀ {h : ℝ → ℝ}, Continuous h → Measurable fun t => (GammaWeightedTransform μ h (L t) : ℂ) := fun a =>
    Complex.measurable_ofReal.comp ((measurable_GB a).comp c.measurable)
  have ii : ∀ h ∈ HS, ∀ s, MellinIntegrable η L ω s → MellinIntegrable η L (fun t => ω t * GammaWeightedTransform μ h (L t)) s := fun h hh s a => by
    obtain ⟨hc, C, b⟩ := HS_bd hh
    simpa only [MellinIntegrable, mul_right_comm] using a.mul_bdd (mm hc).aestronglyMeasurable
      (.of_forall fun t => by simpa using abs_GB_le hμ b (p t).le)
  have k : ∀ h ∈ HS, Hol x (MellinIntegral η L fun t => ω t * GammaWeightedTransform μ h (L t)) := fun h hh => by
    induction hh using Submodule.span_induction with
    | mem _ m => obtain ⟨l, l0, rfl⟩ := m; exact H l l0
    | zero => exact (hol_const 0).congr (by simp [MellinIntegral, GammaWeightedTransform])
    | add f g a b u w =>
      refine (u.add w).congr (i.mono fun s z => ?_)
      obtain ⟨fc, C, fb⟩ := HS_bd a
      obtain ⟨gc, D, gb⟩ := HS_bd b
      rw [MellinIntegral, MellinIntegral, MellinIntegral, ← integral_add (ii f a s z) (ii g b s z)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [GammaWeightedTransform, Pi.add_apply, mul_add, integral_add (integrableOn_gam_mul hμ fc fb (p t).le) (integrableOn_gam_mul hμ gc gb (p t).le)]
      push_cast; ring
    | smul r f a u =>
      refine ((hol_const r).mul u).congr (.of_forall fun s => ?_)
      rw [MellinIntegral, MellinIntegral, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [GammaWeightedTransform, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, integral_const_mul]
      push_cast; ring
  obtain ⟨y, hy⟩ := ev_lR.1 i
  obtain ⟨N, hN⟩ := exists_nat_gt (y - (x.re - 1))
  obtain ⟨h, a, C, b⟩ := kill hμ N
  obtain ⟨hc, D, hD⟩ := HS_bd a
  have g0 : (GammaWeightedTransform μ 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (GB_pos_of_pos hμ continuous_one (C := 1) (by simp) (by simp) le_rfl).ne'
  have E := differentiableOn_mellin_halfPlane (μ := η) c p (ω := fun t => ω t * (GammaWeightedTransform μ h (L t) - GammaWeightedTransform μ 1 0)) (m.mul ((mm hc).sub measurable_const))
    (a := x.re - 1) fun σ hσ => by
      refine ((hy (σ + (μ + (N + 1 : ℕ)) : ℝ) (by simp only [Complex.ofReal_re]; push_cast; linarith)).norm.const_mul C).mono'
        ((m.mul ((mm hc).sub measurable_const)).mul (continuous_ofReal_cpow_of_pos c p _).measurable).aestronglyMeasurable (.of_forall fun t => ?_)
      simp only [norm_mul, norm_ofReal_cpow_eq_rpow_re_of_pos p, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [Real.rpow_add (p t)]
      calc _ ≤ ‖ω t‖ * (C * L t ^ (μ + (N + 1 : ℕ))) * L t ^ σ := by
            gcongr; exacts [(Real.rpow_pos_of_pos (p t) _).le, b _ (p t)]
        _ = _ := by ring
  refine ((hol_const (GammaWeightedTransform μ 1 0 : ℂ)⁻¹).mul ((k h a).add ((hol_const (-1)).mul (hol_of E)))).congr (i.mono fun s z => ?_)
  simp only [MellinIntegral, mul_sub, sub_mul]
  rw [integral_sub (ii h a s z) (by simpa only [mul_right_comm] using z.mul_const (GammaWeightedTransform μ 1 0 : ℂ))]
  simp only [mul_right_comm _ (GammaWeightedTransform μ 1 0 : ℂ), integral_mul_const]
  field_simp; ring
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleEstimates
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open ArchimedeanUnfolding₂ (Hol hol_div)
theorem glue {f g₀ : ℂ → ℂ} {y : ℂ} {d : ℕ} (df : Differentiable ℂ f) (hg : AnalyticAt ℂ g₀ y)
    (e : ∀ᶠ z in 𝓝 y, f z = (z - y) ^ d • g₀ z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g y = g₀ y ∧ ∀ z, f z = (z - y) ^ d * g z := by
  classical
  refine ⟨fun z => if z = y then g₀ y else f z / (z - y) ^ d, fun z => ?_, by simp, fun z => ?_⟩
  · by_cases hz : z = y
    · subst hz
      refine hg.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [e] with w hw
      by_cases hw' : w = z
      · simp [hw']
      · have : (w - z) ^ d ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hw')
        simp only [hw', if_false, hw, smul_eq_mul]
        field_simp
    · have : DifferentiableAt ℂ (fun z => f z / (z - y) ^ d) z :=
        (df z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hz))
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [show w ≠ y from hw]
  · by_cases hz : z = y
    · subst hz
      simpa using e.self_of_nhds
    · have : (z - y) ^ d ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
      simp only [hz, if_false]
      field_simp
theorem closeC {y : ℂ} {Is Ms I0 M0 : ℂ → ℂ} (dS : Differentiable ℂ Is) (dM : Differentiable ℂ Ms)
    (d0 : Differentiable ℂ I0) (S0 : Is ≠ 0) (M1 : Ms y ≠ 0) (e0 : ∀ᶠ s in lR, M0 s * Is s = Ms s * I0 s)
    (H : ∀ ε > (0 : ℝ), ∃ I M : ℂ → ℂ, Differentiable ℂ I ∧ Hol y M ∧ (∀ᶠ s in lR, M s * Is s = Ms s * I s) ∧
      ∀ s ∈ Metric.sphere y 1, ‖I0 s - I s‖ ≤ ε) : Hol y M0 := by
  have aS : AnalyticAt ℂ Is y := dS.analyticAt y
  have a0 : AnalyticAt ℂ I0 y := d0.analyticAt y
  have aM : AnalyticAt ℂ Ms y := dM.analyticAt y
  have ne : analyticOrderAt Is y ≠ ⊤ := fun z => S0 <|
    (dS.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq analyticOnNhd_const
      ((analyticOrderAt_eq_top.1 z))
  obtain ⟨d, hd'⟩ := ENat.ne_top_iff_exists.1 ne
  have hd := hd'.symm
  have ordK : ∀ I M : ℂ → ℂ, Differentiable ℂ I → Hol y M → (∀ᶠ s in lR, M s * Is s = Ms s * I s) →
      (d : ℕ∞) ≤ analyticOrderAt I y := fun I M dI hM e => by
    obtain ⟨p, q, a, b, c, f⟩ := hM
    have U : IsOpen {s : ℂ | y.re - 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have yU : y ∈ {s : ℂ | y.re - 1 < s.re} := sub_one_lt y.re
    obtain ⟨x, hx⟩ := ev_lR.1 (e.and f)
    have k := ((a.mul dS.differentiableOn).analyticOnNhd U).eqOn_of_preconnected_of_eventuallyEq
      (((b.mul dM.differentiableOn).mul dI.differentiableOn).analyticOnNhd U) (convex_halfSpace_re_gt _).isPreconnected
      (z₀ := (max x y.re + 1 : ℝ)) (by simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith [le_max_right x y.re]) (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show x < Complex.re ((max x y.re + 1 : ℝ) : ℂ) by simp only [Complex.ofReal_re]; linarith [le_max_left x y.re])] with s hs
        simp only [Pi.mul_apply, ← (hx s hs).2]; linear_combination q s * (hx s hs).1)
    have ap : AnalyticAt ℂ p y := a.analyticAt (U.mem_nhds yU)
    have aq : AnalyticAt ℂ q y := b.analyticAt (U.mem_nhds yU)
    have aI : AnalyticAt ℂ I y := dI.analyticAt y
    have ev : (p * Is) =ᶠ[𝓝 y] (q * Ms * I) := by
      filter_upwards [U.mem_nhds yU] with s hs using k hs
    have o := analyticOrderAt_congr ev
    rw [analyticOrderAt_mul ap aS, analyticOrderAt_mul (aq.mul aM) aI, analyticOrderAt_mul aq aM,
      aq.analyticOrderAt_eq_zero.2 c, aM.analyticOrderAt_eq_zero.2 M1, hd, zero_add, zero_add] at o
    exact o ▸ le_add_self
  have ord0 : (d : ℕ∞) ≤ analyticOrderAt I0 y := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero a0).2 fun j hj => ?_
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)
    have fj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
    obtain ⟨I, M, dI, hM, e, b⟩ := H (ε / j.factorial) (by positivity)
    have z := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (dI.analyticAt y)).1 (ordK I M dI hM e) j hj
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun s => I0 s - I s) j one_pos
      (d0.sub dI).diffContOnCl b
    rw [iteratedDeriv_fun_sub a0.contDiffAt (dI.analyticAt y).contDiffAt, z, sub_zero] at this
    simpa [mul_div_cancel₀ _ fj.ne'] using this
  obtain ⟨g₀, ag, eg⟩ := (natCast_le_analyticOrderAt a0).1 ord0
  obtain ⟨h₀, ah, nh, eh⟩ := (aS.analyticOrderAt_eq_natCast).1 hd
  obtain ⟨R, dR, -, eR⟩ := glue d0 ag eg
  obtain ⟨J, dJ, vJ, eJ⟩ := glue dS ah eh
  refine hol_div (p := Ms * R) (q := J) (dM.mul dR) dJ (vJ ▸ nh) ?_
  obtain ⟨x, hx⟩ := ev_lR.1 e0
  refine ev_lR.2 ⟨max x (y.re + 1), fun s hs => ?_⟩
  have h1 := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  have h2 : s ≠ y := fun e => by
    have := (le_max_right x (y.re + 1)).trans_lt hs
    rw [e] at this; linarith
  have h3 : (s - y) ^ d ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h2)
  rw [eJ s, eR s] at h1
  refine mul_left_cancel₀ h3 ?_
  simp only [Pi.mul_apply]
  linear_combination h1
end RankinSelbergTheory.PoleAnalysis.PoleEstimates
end
end
