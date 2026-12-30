import Mathlib
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Statement
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.ComplexPrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.HeckeCharacters
section
open Complex MeasureTheory Filter Set Topology
noncomputable section
namespace BaseChangeAndInduction.DiscreteSeriesGammaIntegrals

lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(b * t))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s) (b := b) hs one_pos hb
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

def gF (a c : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (a - 1) * cexp (-(c * t))

lemma continuousOn_gF_Ioi (a c : ℂ) : ContinuousOn (gF a c) (Ioi 0) := by
  unfold gF
  refine ContinuousOn.mul ?_ (by fun_prop)
  exact (continuous_ofReal.continuousOn).cpow continuousOn_const
    (fun t ht => Or.inl (by simpa using ht))

lemma norm_gF_eq_rpow_mul_exp (a c : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖gF a c t‖ = t ^ (a.re - 1) * Real.exp (-(c.re * t)) := by
  unfold gF
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

lemma integrableOn_gF_Ioi {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) : IntegrableOn (gF a c) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re - 1) (by linarith) hc)
    ((continuousOn_gF_Ioi a c).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (norm_gF_eq_rpow_mul_exp a c ht).le

lemma differentiableAt_gamma_integral_rate {a c₀ : ℂ} (ha : 0 < a.re) (hc : 0 < c₀.re) :
    DifferentiableAt ℂ (fun c => ∫ t in Ioi (0 : ℝ), gF a c t) c₀ := by
  have hb : 0 < c₀.re / 2 := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun c t => gF a c t) (F' := fun c t => -(t : ℂ) * gF a c t) (x₀ := c₀)
    (s := Metric.ball c₀ (c₀.re / 2)) (bound := fun t => t ^ a.re * Real.exp (-(c₀.re / 2 * t)))
    (Metric.ball_mem_nhds _ hb)
    (Eventually.of_forall fun c => (continuousOn_gF_Ioi a c).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_gF_Ioi ha hc)
    (ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (by fun_prop) (continuousOn_gF_Ioi a c₀)) measurableSet_Ioi)
    ?_ (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hb) ?_
  · exact key.2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht c hcb
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, norm_neg, norm_gF_eq_rpow_mul_exp a c ht', Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
    have h1 : c₀.re / 2 ≤ c.re := by
      have h2 := Complex.abs_re_le_norm (c - c₀)
      rw [Metric.mem_ball, dist_eq_norm] at hcb
      have h3 := abs_le.1 h2
      simp only [sub_re] at h3
      linarith [h3.1]
    have h4 : t * (t ^ (a.re - 1)) = t ^ a.re := by
      rw [← Real.rpow_one_add' ht'.le (by linarith [ha] : (1 : ℝ) + (a.re - 1) ≠ 0)]
      ring_nf
    rw [← mul_assoc, h4]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht'.le _)
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · filter_upwards with t c _
    unfold gF
    have h0 : HasDerivAt (fun c : ℂ => c * (t : ℂ)) (t : ℂ) c := hasDerivAt_mul_const _
    have h2 := (h0.fun_neg.cexp).const_mul ((t : ℂ) ^ (a - 1))
    refine h2.congr_deriv ?_
    ring

lemma gam_c {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(c * t)) = (1 / c) ^ a * Gamma a := by
  have hU : IsOpen {c : ℂ | 0 < c.re} := isOpen_lt continuous_const continuous_re
  have hconv : IsPreconnected {c : ℂ | 0 < c.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun c => ∫ t in Ioi (0 : ℝ), gF a c t) {c : ℂ | 0 < c.re} :=
    DifferentiableOn.analyticOnNhd (fun c hc' => (differentiableAt_gamma_integral_rate ha hc').differentiableWithinAt) hU
  have hg : AnalyticOnNhd ℂ (fun c => (1 / c) ^ a * Gamma a) {c : ℂ | 0 < c.re} := by
    refine DifferentiableOn.analyticOnNhd (fun c hc' => ?_) hU
    have hc0 : c ≠ 0 := fun h => by simp [h] at hc'
    have hre : 0 < (1 / c).re := by
      rw [one_div, inv_re]
      exact div_pos hc' (normSq_pos.2 hc0)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul_const ?_ _
    exact DifferentiableAt.cpow_const (by fun_prop (disch := exact hc0)) (Or.inl hre)
  have hfr : ∃ᶠ z in 𝓝[≠] (1 : ℂ), (fun c => ∫ t in Ioi (0 : ℝ), gF a c t) z = (fun c => (1 / c) ^ a * Gamma a) z := by
    have ht : Tendsto (fun n : ℕ => (1 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add this
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
        exact_mod_cast this.ne'
    refine ht.frequently (Eventually.of_forall fun n => ?_).frequently
    have hr : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    have := integral_cpow_mul_exp_neg_mul_Ioi ha hr
    simp only [gF]
    push_cast at this ⊢
    exact this
  have := hf.eqOn_of_preconnected_of_frequently_eq hg hconv (by simp) hfr
  exact this hc

lemma comp_eps {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (f : ℝ → ℂ) : ∫ x, f (ε * x) = ∫ x, f x := by
  rcases hε with rfl | rfl
  · simp
  · simpa using integral_neg_eq_self f volume

lemma int_half {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (f : ℝ → ℂ) (h : ∀ x, ε * x < 0 → f x = 0) :
    ∫ x, f x = ∫ y in Ioi (0 : ℝ), f (ε * y) := by
  rw [← comp_eps hε f]
  symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx hn
  have hx' : x < 0 := lt_of_le_of_ne (not_lt.1 hn) hx
  refine h _ ?_
  have : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [← mul_assoc, this, one_mul]
  exact hx'

lemma integrable_half {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {f : ℝ → ℝ} (h : ∀ x, ε * x < 0 → f x = 0)
    (hi : IntegrableOn (fun y => f (ε * y)) (Ioi 0)) : Integrable f := by
  have e2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : Integrable (fun y => f (ε * y)) := by
    have h2 := (integrable_indicator_iff measurableSet_Ioi).2 hi
    refine h2.congr ?_
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with x hx
    by_cases hp : 0 < x
    · simp [hp]
    · have hx' : x < 0 := lt_of_le_of_ne (not_lt.1 hp) hx
      have : f (ε * x) = 0 := h _ (by rw [← mul_assoc, e2, one_mul]; exact hx')
      simp [hp, this]
  rcases hε with rfl | rfl
  · simpa using h1
  · simpa using h1.comp_neg

end BaseChangeAndInduction.DiscreteSeriesGammaIntegrals
end
end
section
open Complex MeasureTheory Filter Set Topology
noncomputable section
namespace BaseChangeAndInduction.DiscreteSeriesGammaIntegrals

def DiscreteSeriesWhittaker (κ : ℕ) (r a b c d : ℝ) : ℂ :=
  if 0 < a * d - b * c then ((a * d - b * c : ℝ) : ℂ) ^ ((κ : ℂ) / 2 + r * I) * (((c : ℂ) * I + d) ^ κ)⁻¹ *
    cexp (2 * Real.pi * I * (((a : ℂ) * I + b) / ((c : ℂ) * I + d))) else 0

lemma Wf_pos {κ : ℕ} {r a b c d : ℝ} (h : 0 < a * d - b * c) : DiscreteSeriesWhittaker κ r a b c d =
    ((a * d - b * c : ℝ) : ℂ) ^ ((κ : ℂ) / 2 + r * I) * (((c : ℂ) * I + d) ^ κ)⁻¹ *
    cexp (2 * Real.pi * I * (((a : ℂ) * I + b) / ((c : ℂ) * I + d))) := if_pos h

lemma Wf_nonpos {κ : ℕ} {r a b c d : ℝ} (h : a * d - b * c ≤ 0) : DiscreteSeriesWhittaker κ r a b c d = 0 := if_neg (not_lt.2 h)

lemma automorphyFactor_at_I_ne_zero {a b c d : ℝ} (h : a * d - b * c ≠ 0) : (c : ℂ) * I + d ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  exact h (by rw [h1, h2]; ring)

lemma pne {a b c d : ℝ} (h : a * d - b * c ≠ 0) : (a : ℂ) * I + b ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  exact h (by rw [h1, h2]; ring)

lemma sq_add_sq_pos_of_det_ne_zero {a b c d : ℝ} (h : a * d - b * c ≠ 0) : 0 < c ^ 2 + d ^ 2 := by
  by_contra hn
  have h1 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  have h2 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  exact h (by rw [h1, h2]; ring)

lemma Wf_n (κ : ℕ) (r a b c d x : ℝ) :
    DiscreteSeriesWhittaker κ r (a + x * c) (b + x * d) c d = cexp (2 * Real.pi * I * x) * DiscreteSeriesWhittaker κ r a b c d := by
  have hd : (a + x * c) * d - (b + x * d) * c = a * d - b * c := by ring
  by_cases h : 0 < a * d - b * c
  · rw [Wf_pos (by rwa [hd]), Wf_pos h, hd]
    have hj := automorphyFactor_at_I_ne_zero h.ne'
    have : (((a + x * c : ℝ) : ℂ) * I + ((b + x * d : ℝ) : ℂ)) / ((c : ℂ) * I + d) =
        ((a : ℂ) * I + b) / ((c : ℂ) * I + d) + x := by
      rw [eq_comm, div_add' _ _ _ hj]
      congr 1
      push_cast
      ring
    rw [this, mul_add, Complex.exp_add]
    ring
  · rw [Wf_nonpos (by rw [hd]; exact not_lt.1 h), Wf_nonpos (not_lt.1 h), mul_zero]

lemma pc {ρ : ℝ} (h : 0 < ρ) (u : ℂ) : (ρ : ℂ) ^ u = cexp (Real.log ρ * u) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast h.ne'), ofReal_log h.le]

lemma ofReal_mul_cpow_of_pos {ρ ρ' : ℝ} (h : 0 < ρ) (h' : 0 < ρ') (u : ℂ) :
    ((ρ * ρ' : ℝ) : ℂ) ^ u = (ρ : ℂ) ^ u * (ρ' : ℂ) ^ u := by
  rw [pc (mul_pos h h'), pc h, pc h', Real.log_mul h.ne' h'.ne', ← Complex.exp_add]
  push_cast
  ring_nf

lemma Wf_sc (κ : ℕ) (r a b c d : ℝ) {z : ℝ} (hz : z ≠ 0) :
    DiscreteSeriesWhittaker κ r (z * a) (z * b) (z * c) (z * d) =
      ((SignType.sign z : ℝ) : ℂ) ^ κ * ((|z| : ℝ) : ℂ) ^ (2 * r * I) * DiscreteSeriesWhittaker κ r a b c d := by
  have hd : z * a * (z * d) - z * b * (z * c) = |z| ^ 2 * (a * d - b * c) := by
    rw [sq_abs]; ring
  have hz2 : 0 < |z| := abs_pos.2 hz
  by_cases h : 0 < a * d - b * c
  · rw [Wf_pos (by rw [hd]; positivity), Wf_pos h, hd]
    have hj := automorphyFactor_at_I_ne_zero h.ne'
    have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    have e1 : (((z * a : ℝ) : ℂ) * I + ((z * b : ℝ) : ℂ)) / (((z * c : ℝ) : ℂ) * I + ((z * d : ℝ) : ℂ)) =
        ((a : ℂ) * I + b) / ((c : ℂ) * I + d) := by
      push_cast
      rw [show (z : ℂ) * a * I + z * b = z * ((a : ℂ) * I + b) by ring,
        show (z : ℂ) * c * I + z * d = z * ((c : ℂ) * I + d) by ring, mul_div_mul_left _ _ hzc]
    have e2 : ((z * c : ℝ) : ℂ) * I + ((z * d : ℝ) : ℂ) = z * ((c : ℂ) * I + d) := by
      push_cast; ring
    rw [e1, e2, ofReal_mul_cpow_of_pos (by positivity) h, mul_pow, mul_inv]
    have e3 : ((|z| ^ 2 : ℝ) : ℂ) ^ ((κ : ℂ) / 2 + r * I) = ((|z| : ℝ) : ℂ) ^ κ * ((|z| : ℝ) : ℂ) ^ (2 * r * I) := by
      rw [pc (by positivity), pc hz2, Real.log_pow, ← cpow_natCast, pc hz2, ← Complex.exp_add]
      push_cast
      ring_nf
    have e4 : ((|z| : ℝ) : ℂ) ^ κ * ((z : ℂ) ^ κ)⁻¹ = ((SignType.sign z : ℝ) : ℂ) ^ κ := by
      rw [← inv_pow, ← mul_pow]
      congr 1
      rcases lt_or_gt_of_ne hz with h0 | h0
      · rw [abs_of_neg h0, sign_neg h0]
        push_cast
        field_simp
        simp
      · rw [abs_of_pos h0, sign_pos h0]
        push_cast
        field_simp
        simp
    rw [e3, ← e4]
    ring
  · rw [Wf_nonpos (by rw [hd]; have := not_lt.1 h; nlinarith [sq_nonneg |z|]), Wf_nonpos (not_lt.1 h), mul_zero]

lemma im_div {a b c d : ℝ} : (((a : ℂ) * I + b) / ((c : ℂ) * I + d)).im = (a * d - b * c) / (c ^ 2 + d ^ 2) := by
  rw [Complex.div_im]
  have : normSq ((c : ℂ) * I + d) = c ^ 2 + d ^ 2 := by
    simp [normSq_apply]; ring
  rw [this]
  simp
  ring

lemma Wf_norm (κ : ℕ) (r : ℝ) {a b c d : ℝ} (h : 0 < a * d - b * c) : ‖DiscreteSeriesWhittaker κ r a b c d‖ =
    ((a * d - b * c) / (c ^ 2 + d ^ 2)) ^ ((κ : ℝ) / 2) * Real.exp (-(2 * Real.pi * ((a * d - b * c) / (c ^ 2 + d ^ 2)))) := by
  have hn := sq_add_sq_pos_of_det_ne_zero h.ne'
  rw [Wf_pos h, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos h, Complex.norm_exp, norm_inv, norm_pow]
  have e1 : ((κ : ℂ) / 2 + r * I).re = (κ : ℝ) / 2 := by simp
  have e2 : (2 * (Real.pi : ℂ) * I * (((a : ℂ) * I + b) / ((c : ℂ) * I + d))).re =
      -(2 * Real.pi * ((a * d - b * c) / (c ^ 2 + d ^ 2))) := by
    rw [show (2 * (Real.pi : ℂ) * I * (((a : ℂ) * I + b) / ((c : ℂ) * I + d))) =
      ((2 * Real.pi : ℝ) : ℂ) * (I * (((a : ℂ) * I + b) / ((c : ℂ) * I + d))) by push_cast; ring, re_ofReal_mul, I_mul_re, im_div]
    ring
  have e3 : ‖(c : ℂ) * I + d‖ ^ κ = (c ^ 2 + d ^ 2) ^ ((κ : ℝ) / 2) := by
    have : ‖(c : ℂ) * I + d‖ = (c ^ 2 + d ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Complex.norm_eq_sqrt_sq_add_sq]
      simp
      ring_nf
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    ring_nf
  rw [e1, e2, e3, Real.div_rpow h.le hn.le]
  rfl

lemma exp_bd (M : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ M * Real.exp (-(2 * Real.pi * y)) ≤ M.factorial * Real.exp 1 := by
  have h1 := Real.pow_div_factorial_le_exp (1 + y) (by linarith) M
  have hf : (0 : ℝ) < M.factorial := by positivity
  rw [div_le_iff₀ hf] at h1
  calc (1 + y) ^ M * Real.exp (-(2 * Real.pi * y))
      ≤ Real.exp (1 + y) * M.factorial * Real.exp (-(2 * Real.pi * y)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = M.factorial * Real.exp (1 + y + -(2 * Real.pi * y)) := by rw [Real.exp_add _ (-(2 * Real.pi * y))]; ring
    _ ≤ M.factorial * Real.exp 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf.le
        nlinarith [Real.pi_gt_three]

lemma Wf_bd (κ N : ℕ) (r : ℝ) {a b c d x : ℝ} (h : a * d - b * c ≠ 0) (hx : x ≠ 0) :
    ‖DiscreteSeriesWhittaker κ r (x * a) (x * b) c d‖ * (1 + |x|) ^ N ≤
      (κ + N).factorial * Real.exp 1 * (1 + (c ^ 2 + d ^ 2) / |a * d - b * c|) ^ N := by
  have hn := sq_add_sq_pos_of_det_ne_zero h
  have hq : 0 ≤ (c ^ 2 + d ^ 2) / |a * d - b * c| := by positivity
  have hdet : x * a * d - x * b * c = x * (a * d - b * c) := by ring
  by_cases hp : 0 < x * (a * d - b * c)
  · set D := a * d - b * c with hD
    set q := (c ^ 2 + d ^ 2) / |D| with hq'
    set y := x * D / (c ^ 2 + d ^ 2) with hy'
    have hy : 0 < y := by positivity
    have hxq : |x| = y * q := by
      have : |x| * |D| = x * D := by rw [← abs_mul, abs_of_pos hp]
      rw [hy', hq']
      have hDa : |D| ≠ 0 := abs_ne_zero.2 h
      field_simp
      linarith
    rw [Wf_norm κ r (by rw [hdet]; exact hp), hdet]
    change y ^ ((κ : ℝ) / 2) * Real.exp (-(2 * Real.pi * y)) * (1 + |x|) ^ N ≤ _
    have h1 : y ^ ((κ : ℝ) / 2) ≤ (1 + y) ^ κ := by
      calc y ^ ((κ : ℝ) / 2) ≤ (1 + y) ^ ((κ : ℝ) / 2) :=
            Real.rpow_le_rpow hy.le (by linarith) (by positivity)
        _ ≤ (1 + y) ^ (κ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            have : (0 : ℝ) ≤ κ := by positivity
            linarith)
        _ = (1 + y) ^ κ := Real.rpow_natCast _ _
    have h2 : (1 + |x|) ^ N ≤ (1 + y) ^ N * (1 + q) ^ N := by
      rw [← mul_pow, hxq]
      refine pow_le_pow_left₀ (by positivity) ?_ N
      nlinarith
    have h3 := exp_bd (κ + N) hy.le
    calc y ^ ((κ : ℝ) / 2) * Real.exp (-(2 * Real.pi * y)) * (1 + |x|) ^ N
        ≤ (1 + y) ^ κ * Real.exp (-(2 * Real.pi * y)) * ((1 + y) ^ N * (1 + q) ^ N) := by gcongr
      _ = ((1 + y) ^ (κ + N) * Real.exp (-(2 * Real.pi * y))) * (1 + q) ^ N := by rw [pow_add]; ring
      _ ≤ _ := by gcongr
  · rw [Wf_nonpos (by rw [hdet]; exact not_lt.1 hp)]
    simp only [norm_zero, zero_mul]
    positivity

lemma eps_sq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num

lemma exists_eps {D : ℝ} (h : D ≠ 0) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * D := by
  rcases lt_or_gt_of_ne h with h0 | h0
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

lemma Wf_int {κ : ℕ} (hκ : 1 ≤ κ) (r : ℝ) {a b c d σ : ℝ} (h : a * d - b * c ≠ 0) (hσ : 0 < σ) :
    Integrable fun x : ℝ => ‖DiscreteSeriesWhittaker κ r (x * a) (x * b) c d‖ * ‖x‖ ^ (σ - 1 / 2 - 1) := by
  obtain ⟨ε, hε, hp⟩ := exists_eps h
  have hn := sq_add_sq_pos_of_det_ne_zero h
  have e2 := eps_sq hε
  have hdet (x : ℝ) : x * a * d - x * b * c = x * (a * d - b * c) := by ring
  refine integrable_half hε (fun x hx => ?_) ?_
  · rw [Wf_nonpos (by
      rw [hdet]
      have : x * (a * d - b * c) = (ε * x) * (ε * (a * d - b * c)) := by
        rw [mul_mul_mul_comm, e2, one_mul]
      rw [this]
      exact (mul_neg_of_neg_of_pos hx hp).le)]
    simp
  · set D := a * d - b * c with hD
    set β := ε * D / (c ^ 2 + d ^ 2) with hβ
    have hb : 0 < β := by positivity
    have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
    have := (integrableOn_rpow_mul_exp_neg_mul_Ioi (s := σ - 1 / 2 - 1 + (κ : ℝ) / 2) (by linarith) (b := 2 * Real.pi * β) (by positivity)).const_mul (β ^ ((κ : ℝ) / 2))
    refine IntegrableOn.congr_fun this (fun y hy => ?_) measurableSet_Ioi
    have hy' : (0 : ℝ) < y := hy
    have hyD : ε * y * a * d - ε * y * b * c = y * (ε * D) := by rw [hD]; ring
    have hy3 : (ε * y * a * d - ε * y * b * c) / (c ^ 2 + d ^ 2) = y * β := by rw [hyD, hβ]; ring
    have habs : ‖ε * y‖ = y := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy']
      rcases hε with rfl | rfl <;> simp
    rw [Wf_norm κ r (by rw [hyD]; positivity), hy3, habs]
    rw [Real.mul_rpow hy'.le hb.le, Real.rpow_add hy']
    have : -(2 * Real.pi * (y * β)) = -(2 * Real.pi * β * y) := by ring
    rw [this]
    ring

end BaseChangeAndInduction.DiscreteSeriesGammaIntegrals
end
end
section
open Complex MeasureTheory Filter Set Topology
noncomputable section
namespace BaseChangeAndInduction.DiscreteSeriesGammaIntegrals

def cR (e : ℕ) (u : ℂ) (x : ℝ) : ℂ := ((SignType.sign x : ℝ) : ℂ) ^ e * ((|x| : ℝ) : ℂ) ^ u

lemma sign_eps {ε y : ℝ} (hε : ε = 1 ∨ ε = -1) (hy : 0 < y) : ((SignType.sign (ε * y) : ℝ) : ℂ) = ε := by
  rcases hε with rfl | rfl
  · simp [sign_pos hy]
  · rw [sign_neg (by linarith)]; simp

lemma abs_eps {ε y : ℝ} (hε : ε = 1 ∨ ε = -1) (hy : 0 < y) : |ε * y| = y := by
  rw [abs_mul, abs_of_pos hy]
  rcases hε with rfl | rfl <;> simp

lemma ofReal_inv_cpow_of_pos {y : ℝ} (h : 0 < y) (u : ℂ) : ((y⁻¹ : ℝ) : ℂ) ^ u = (y : ℂ) ^ (-u) := by
  rw [pc (inv_pos.2 h), pc h, Real.log_inv]
  push_cast
  ring_nf

lemma f1_eval (L e : ℕ) (r t : ℝ) (s : ℂ) {a b c d ε y : ℝ} (hε : ε = 1 ∨ ε = -1) (hp : 0 < ε * (a * d - b * c))
    (hy : 0 < y) :
    DiscreteSeriesWhittaker (L + 1) r (ε * y * a) (ε * y * b) c d * cR e (t * I) (ε * y) * ((‖ε * y‖ : ℝ) : ℂ) ^ (s - 1 / 2 - 1) =
      ((ε : ℂ) ^ e * ((ε * (a * d - b * c) : ℝ) : ℂ) ^ (((L + 1 : ℕ) : ℂ) / 2 + r * I) * (((c : ℂ) * I + d) ^ (L + 1))⁻¹) *
      ((y : ℂ) ^ ((s + (r + t) * I + (L : ℂ) / 2) - 1) *
        cexp (-((-(2 * Real.pi * I * ε * (((a : ℂ) * I + b) / ((c : ℂ) * I + d)))) * y))) := by
  have hdet : ε * y * a * d - ε * y * b * c = y * (ε * (a * d - b * c)) := by ring
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [Wf_pos (by rw [hdet]; positivity), hdet, ofReal_mul_cpow_of_pos hy hp]
  unfold cR
  rw [sign_eps hε hy, abs_eps hε hy, Real.norm_eq_abs, abs_eps hε hy]
  have ey : (y : ℂ) ^ (((L + 1 : ℕ) : ℂ) / 2 + r * I) * (y : ℂ) ^ (t * I) * (y : ℂ) ^ (s - 1 / 2 - 1) =
      (y : ℂ) ^ ((s + (r + t) * I + (L : ℂ) / 2) - 1) := by
    rw [← cpow_add _ _ hy0, ← cpow_add _ _ hy0]
    congr 1
    push_cast
    ring
  have ex : cexp (2 * Real.pi * I * ((((ε * y * a : ℝ) : ℂ) * I + ((ε * y * b : ℝ) : ℂ)) / ((c : ℂ) * I + d))) =
      cexp (-((-(2 * Real.pi * I * ε * (((a : ℂ) * I + b) / ((c : ℂ) * I + d)))) * y)) := by
    congr 1
    push_cast
    ring
  rw [ex, ← ey]
  ring

lemma f2_eval (L e : ℕ) (r t : ℝ) (s : ℂ) {a b c d η y : ℝ} (hη : η = 1 ∨ η = -1) (hp : 0 < -(η * (a * d - b * c)))
    (hy : 0 < y) :
    DiscreteSeriesWhittaker (L + 1) r c d (a / (η * y)) (b / (η * y)) * cR e (-(t * I)) (η * y) * ((‖η * y‖ : ℝ) : ℂ) ^ (1 - s - 1 / 2 - 1) =
      ((η : ℂ) ^ (e + (L + 1)) * ((-(η * (a * d - b * c)) : ℝ) : ℂ) ^ (((L + 1 : ℕ) : ℂ) / 2 + r * I) * (((a : ℂ) * I + b) ^ (L + 1))⁻¹) *
      ((y : ℂ) ^ (((L : ℂ) / 2 + 1 - (s + (r + t) * I)) - 1) *
        cexp (-((-(2 * Real.pi * I * η * (((c : ℂ) * I + d) / ((a : ℂ) * I + b)))) * y))) := by
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have e2 := eps_sq hη
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη0
  have hD : a * d - b * c ≠ 0 := fun h => by simp [h] at hp
  have hpz := pne hD
  have hdet : c * (b / (η * y)) - d * (a / (η * y)) = (-(η * (a * d - b * c))) * y⁻¹ := by
    rcases hη with rfl | rfl <;> field_simp <;> ring
  rw [Wf_pos (by rw [hdet]; positivity), hdet, ofReal_mul_cpow_of_pos hp (inv_pos.2 hy), ofReal_inv_cpow_of_pos hy]
  unfold cR
  rw [sign_eps hη hy, abs_eps hη hy, Real.norm_eq_abs, abs_eps hη hy]
  have hq : ((a / (η * y) : ℝ) : ℂ) * I + ((b / (η * y) : ℝ) : ℂ) = ((a : ℂ) * I + b) / (η * y) := by
    push_cast
    ring
  have ey : (y : ℂ) ^ (-(((L + 1 : ℕ) : ℂ) / 2 + r * I)) * (y : ℂ) ^ (L + 1) * (y : ℂ) ^ (-(t * I)) * (y : ℂ) ^ (1 - s - 1 / 2 - 1) =
      (y : ℂ) ^ (((L : ℂ) / 2 + 1 - (s + (r + t) * I)) - 1) := by
    rw [← cpow_natCast (y : ℂ) (L + 1), ← cpow_add _ _ hy0, ← cpow_add _ _ hy0, ← cpow_add _ _ hy0]
    congr 1
    push_cast
    ring
  have ex : ((c : ℂ) * I + d) / (((a : ℂ) * I + b) / (η * y)) = η * y * (((c : ℂ) * I + d) / ((a : ℂ) * I + b)) := by
    field_simp
  rw [hq, ex, ← ey, div_pow, inv_div, mul_pow]
  have ee : cexp (2 * Real.pi * I * ((η : ℂ) * y * (((c : ℂ) * I + d) / ((a : ℂ) * I + b)))) =
      cexp (-((-(2 * Real.pi * I * η * (((c : ℂ) * I + d) / ((a : ℂ) * I + b)))) * y)) := by
    congr 1
    ring
  rw [ee]
  field_simp
  ring

lemma Cre {ε a b c d : ℝ} (hp : 0 < ε * (a * d - b * c)) :
    0 < (-(2 * Real.pi * I * ε * (((a : ℂ) * I + b) / ((c : ℂ) * I + d)))).re := by
  have hD : a * d - b * c ≠ 0 := fun h => by simp [h] at hp
  have hn := sq_add_sq_pos_of_det_ne_zero hD
  have e : -(2 * Real.pi * I * ε * (((a : ℂ) * I + b) / ((c : ℂ) * I + d))) =
      ((2 * Real.pi * ε : ℝ) : ℂ) * (-(I * (((a : ℂ) * I + b) / ((c : ℂ) * I + d)))) := by
    push_cast
    ring
  rw [e, re_ofReal_mul, neg_re, I_mul_re, im_div, neg_neg]
  have : 2 * Real.pi * ε * ((a * d - b * c) / (c ^ 2 + d ^ 2)) = 2 * Real.pi * ((ε * (a * d - b * c)) / (c ^ 2 + d ^ 2)) := by
    ring
  rw [this]
  have := Real.pi_pos
  positivity

lemma Z1 (L e : ℕ) (r t : ℝ) (s : ℂ) {a b c d ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hp : 0 < ε * (a * d - b * c))
    (hz : 0 < (s + (r + t) * I + (L : ℂ) / 2).re) :
    ∫ x : ℝ, DiscreteSeriesWhittaker (L + 1) r (x * a) (x * b) c d * cR e (t * I) x * ((‖x‖ : ℝ) : ℂ) ^ (s - 1 / 2 - 1) =
      ((ε : ℂ) ^ e * ((ε * (a * d - b * c) : ℝ) : ℂ) ^ (((L + 1 : ℕ) : ℂ) / 2 + r * I) * (((c : ℂ) * I + d) ^ (L + 1))⁻¹) *
      ((1 / (-(2 * Real.pi * I * ε * (((a : ℂ) * I + b) / ((c : ℂ) * I + d))))) ^ (s + (r + t) * I + (L : ℂ) / 2) *
        Gamma (s + (r + t) * I + (L : ℂ) / 2)) := by
  rw [int_half hε _ (fun x hx => ?_)]
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => f1_eval L e r t s hε hp hy), integral_const_mul,
      gam_c hz (Cre hp)]
  · have e2 := eps_sq hε
    rw [Wf_nonpos, zero_mul, zero_mul]
    have h1 : x * a * d - x * b * c = (ε * x) * (ε * (a * d - b * c)) := by
      rw [mul_mul_mul_comm, e2, one_mul]; ring
    rw [h1]
    exact (mul_neg_of_neg_of_pos hx hp).le

lemma Z2 (L e : ℕ) (r t : ℝ) (s : ℂ) {a b c d η : ℝ} (hη : η = 1 ∨ η = -1) (hp : 0 < -(η * (a * d - b * c)))
    (hz : 0 < ((L : ℂ) / 2 + 1 - (s + (r + t) * I)).re) :
    ∫ x : ℝ, DiscreteSeriesWhittaker (L + 1) r c d (a / x) (b / x) * cR e (-(t * I)) x * ((‖x‖ : ℝ) : ℂ) ^ (1 - s - 1 / 2 - 1) =
      ((η : ℂ) ^ (e + (L + 1)) * ((-(η * (a * d - b * c)) : ℝ) : ℂ) ^ (((L + 1 : ℕ) : ℂ) / 2 + r * I) * (((a : ℂ) * I + b) ^ (L + 1))⁻¹) *
      ((1 / (-(2 * Real.pi * I * η * (((c : ℂ) * I + d) / ((a : ℂ) * I + b))))) ^ ((L : ℂ) / 2 + 1 - (s + (r + t) * I)) *
        Gamma ((L : ℂ) / 2 + 1 - (s + (r + t) * I))) := by
  have hp' : 0 < η * (c * b - d * a) := by linarith
  rw [int_half hη _ (fun x hx => ?_)]
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => f2_eval L e r t s hη hp hy), integral_const_mul,
      gam_c hz (Cre hp')]
  · have e2 := eps_sq hη
    have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    rw [Wf_nonpos, zero_mul, zero_mul]
    have h1 : c * (b / x) - d * (a / x) = (-(η * (a * d - b * c))) / (η * x) := by
      rcases hη with rfl | rfl <;> field_simp <;> ring
    rw [h1]
    exact (div_neg_of_pos_of_neg hp hx).le

lemma cpm {ρ : ℝ} (h : 0 < ρ) {x : ℂ} (hx : x ≠ 0) (z : ℂ) : ((ρ : ℂ) * x) ^ z = (ρ : ℂ) ^ z * x ^ z := by
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hρ hx), log_ofReal_mul h hx, pc h, cpow_def_of_ne_zero hx, add_mul, Complex.exp_add]

lemma cp1 {ρ : ℝ} (h : 0 < ρ) {A : ℂ} (hA : 0 < A.re) (z : ℂ) :
    (1 / ((ρ : ℂ) * A)) ^ z = (ρ : ℂ) ^ (-z) * (A ^ z)⁻¹ := by
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hA0 : A ≠ 0 := fun h0 => by simp [h0] at hA
  have e : 1 / ((ρ : ℂ) * A) = ((ρ⁻¹ : ℝ) : ℂ) * A⁻¹ := by
    push_cast
    field_simp
  rw [e, cpm (inv_pos.2 h) (inv_ne_zero hA0), ofReal_inv_cpow_of_pos h, inv_cpow _ _ (mem_slitPlane_iff_arg.1 (Or.inl hA)).1]

lemma cp2 {ρ : ℝ} (h : 0 < ρ) {A : ℂ} (hA : 0 < A.re) (z : ℂ) :
    (1 / ((ρ : ℂ) * A⁻¹)) ^ z = (ρ : ℂ) ^ (-z) * A ^ z := by
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hA0 : A ≠ 0 := fun h0 => by simp [h0] at hA
  have e : 1 / ((ρ : ℂ) * A⁻¹) = ((ρ⁻¹ : ℝ) : ℂ) * A := by
    push_cast
    field_simp
  rw [e, cpm (inv_pos.2 h) hA0, ofReal_inv_cpow_of_pos h]

lemma alg {E E2 B U J P T T' Az G G' S : ℂ} (hJ : J ≠ 0) (hP : P ≠ 0) (hT : T ≠ 0) (hA : Az ≠ 0) (hG : G ≠ 0)
    (h3 : E * B = S * E2) :
    (E * U * P⁻¹) * ((T' * ((B * P * J⁻¹) * Az⁻¹)) * G') =
      (S * ((2 * T' * G') / (2 * T * G))) * ((E2 * U * J⁻¹) * ((T * Az⁻¹) * G)) := by
  have : (E * U * P⁻¹) * ((T' * ((B * P * J⁻¹) * Az⁻¹)) * G') = (E * B) * (U * J⁻¹ * T' * Az⁻¹ * G') := by
    field_simp
  rw [this, h3]
  field_simp

end BaseChangeAndInduction.DiscreteSeriesGammaIntegrals
end
end
section
open Complex MeasureTheory Filter Set Topology
noncomputable section
namespace BaseChangeAndInduction.DiscreteSeriesGammaIntegrals

theorem discreteSeriesWhittaker_functional_equation (L e : ℕ) (r t : ℝ) (s : ℂ) {a b c d ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hp : 0 < ε * (a * d - b * c))
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ x : ℝ, DiscreteSeriesWhittaker (L + 1) r c d (a / x) (b / x) * cR e (-(t * I)) x * ((‖x‖ : ℝ) : ℂ) ^ (1 - s - 1 / 2 - 1) =
      (((-1) ^ e * I * I ^ L) * (Gammaℂ ((L : ℂ) / 2 + 1 - (s + (r + t) * I)) / Gammaℂ (s + (r + t) * I + (L : ℂ) / 2))) *
      ∫ x : ℝ, DiscreteSeriesWhittaker (L + 1) r (x * a) (x * b) c d * cR e (t * I) x * ((‖x‖ : ℝ) : ℂ) ^ (s - 1 / 2 - 1) := by
  have hD : a * d - b * c ≠ 0 := fun h => by simp [h] at hp
  have hL : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
  have hre : (s + (r + t) * I + (L : ℂ) / 2).re = s.re + (L : ℝ) / 2 := by simp
  have hre' : ((L : ℂ) / 2 + 1 - (s + (r + t) * I)).re = (L : ℝ) / 2 + 1 - s.re := by simp
  have hz : 0 < (s + (r + t) * I + (L : ℂ) / 2).re := by rw [hre]; linarith
  have hz' : 0 < ((L : ℂ) / 2 + 1 - (s + (r + t) * I)).re := by rw [hre']; linarith
  have hη : -ε = 1 ∨ -ε = -1 := by
    rcases hε with rfl | rfl
    · right; rfl
    · left; norm_num
  have hp2 : 0 < -(-ε * (a * d - b * c)) := by linarith
  rw [Z2 L e r t s hη hp2 hz', Z1 L e r t s hε hp hz]
  have hj := automorphyFactor_at_I_ne_zero hD
  have hpz := pne hD
  have hε2 : (ε : ℂ) * ε = 1 := by exact_mod_cast eps_sq hε
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  set p : ℂ := (a : ℂ) * I + b with hpdef
  set j : ℂ := (c : ℂ) * I + d with hjdef
  set z : ℂ := s + (r + t) * I + (L : ℂ) / 2 with hzdef
  set z' : ℂ := (L : ℂ) / 2 + 1 - (s + (r + t) * I) with hzdef'
  set A : ℂ := -(I * ε * (p / j)) with hAdef
  have hC : -(2 * Real.pi * I * ε * (p / j)) = ((2 * Real.pi : ℝ) : ℂ) * A := by
    rw [hAdef]; push_cast; ring
  have hA : 0 < A.re := by
    have := Cre hp
    rw [← hpdef, ← hjdef, hC, re_ofReal_mul] at this
    by_contra hn
    have h2 := mul_nonpos_of_nonneg_of_nonpos hπ.le (not_lt.1 hn)
    linarith
  have hA0 : A ≠ 0 := fun h0 => by simp [h0] at hA
  have hjp : p / j * (j / p) = 1 := by field_simp
  have hinv : A⁻¹ = I * ε * (j / p) := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    calc A * (I * ε * (j / p)) = -(I * I) * ((ε : ℂ) * ε) * (p / j * (j / p)) := by rw [hAdef]; ring
      _ = 1 := by rw [hjp, I_mul_I, hε2]; ring
  have hC' : -(2 * Real.pi * I * ((-ε : ℝ) : ℂ) * (j / p)) = ((2 * Real.pi : ℝ) : ℂ) * A⁻¹ := by
    rw [hinv]; push_cast; ring
  have hT : ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi := by push_cast; rfl
  have hU : -(-ε * (a * d - b * c)) = ε * (a * d - b * c) := by ring
  have hAp : A ^ z' = ((-(I * ε)) ^ (L + 1) * p ^ (L + 1) * (j ^ (L + 1))⁻¹) * (A ^ z)⁻¹ := by
    have h2 : A ^ z' * A ^ z = A ^ (L + 1) := by
      rw [← cpow_add _ _ hA0, ← cpow_natCast]
      congr 1
      rw [hzdef, hzdef']
      push_cast
      ring
    have h3 : A ^ (L + 1) = (-(I * ε)) ^ (L + 1) * p ^ (L + 1) * (j ^ (L + 1))⁻¹ := by
      rw [hAdef, show -(I * (ε : ℂ) * (p / j)) = -(I * ε) * (p / j) by ring, mul_pow, div_pow]
      ring
    rw [← h3, ← h2]
    have : A ^ z ≠ 0 := by simp [cpow_eq_zero_iff, hA0]
    field_simp
  have hG : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hz
  have hTz : (2 * (Real.pi : ℂ)) ^ (-z) ≠ 0 := by
    simp [cpow_eq_zero_iff, Real.pi_ne_zero]
  have hAz : A ^ z ≠ 0 := by simp [cpow_eq_zero_iff, hA0]
  rw [hC, hC', cp1 hπ hA, cp2 hπ hA, hAp, hU, Gammaℂ_def, Gammaℂ_def, hT]
  refine alg (pow_ne_zero _ hj) (pow_ne_zero _ hpz) hTz hAz hG ?_
  have e1 : ((-ε : ℝ) : ℂ) ^ (e + (L + 1)) * (-(I * ε)) ^ (L + 1) =
      (-(ε : ℂ)) ^ e * ((-(ε : ℂ)) * (-(I * ε))) ^ (L + 1) := by
    push_cast
    rw [pow_add, mul_pow]
    ring
  rw [e1, show (-(ε : ℂ)) * (-(I * ε)) = I * ((ε : ℂ) * ε) by ring, hε2, mul_one, neg_pow (ε : ℂ) e, pow_succ]
  ring

lemma Wf_cont {X : Type} [TopologicalSpace X] (κ : ℕ) (r : ℝ) {a b c d : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (hD : ∀ x, a x * d x - b x * c x ≠ 0) :
    Continuous fun x => DiscreteSeriesWhittaker κ r (a x) (b x) (c x) (d x) := by
  have cD : Continuous fun x => a x * d x - b x * c x := (ha.mul hd).sub (hb.mul hc)
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_or_gt_of_ne (hD x₀) with h | h
  · refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
    filter_upwards [cD.continuousAt.eventually_lt continuousAt_const h] with x hx
    exact (Wf_nonpos hx.le).symm
  · have cf : ContinuousAt (fun x => ((a x * d x - b x * c x : ℝ) : ℂ) ^ ((κ : ℂ) / 2 + r * I) *
        (((c x : ℂ) * I + d x) ^ κ)⁻¹ * cexp (2 * Real.pi * I * (((a x : ℂ) * I + b x) / ((c x : ℂ) * I + d x)))) x₀ := by
      have cj : Continuous fun x => (c x : ℂ) * I + d x :=
        ((continuous_ofReal.comp hc).mul continuous_const).add (continuous_ofReal.comp hd)
      have cp : Continuous fun x => (a x : ℂ) * I + b x :=
        ((continuous_ofReal.comp ha).mul continuous_const).add (continuous_ofReal.comp hb)
      have hj := automorphyFactor_at_I_ne_zero (hD x₀)
      refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
      · refine ContinuousAt.cpow (continuous_ofReal.comp cD).continuousAt continuousAt_const (Or.inl ?_)
        simpa using h
      · exact (cj.pow κ).continuousAt.inv₀ (pow_ne_zero _ hj)
      · exact Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (cp.continuousAt.div cj.continuousAt hj))
    refine cf.congr ?_
    filter_upwards [continuousAt_const.eventually_lt cD.continuousAt h] with x hx
    exact (Wf_pos hx).symm

end BaseChangeAndInduction.DiscreteSeriesGammaIntegrals
end
end
section
open Complex MeasureTheory Filter Set Topology
noncomputable section
namespace BaseChangeAndInduction.DiscreteSeriesGammaIntegrals
open AutomorphicRepresentationsGL hiding WBC

def W0 (κ : ℕ) (r : ℝ) (g : GL (Fin 2) ℝ) : ℂ := DiscreteSeriesWhittaker κ r (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)

lemma mul_ent (g h : GL (Fin 2) ℝ) (i j : Fin 2) : (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma gl2_real_det_ne_zero (g : GL (Fin 2) ℝ) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  have := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rwa [Matrix.det_fin_two] at this

lemma d1_val {x : ℝ} (hx : x ≠ 0) : (d1 x).val = !![x, 0; 0, 1] := by
  refine toGL_val ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
  simp [Matrix.det_fin_two_of, hx]

lemma n_val (x : ℝ) : (toGL !![1, x; 0, 1] : GL (Fin 2) ℝ).val = !![1, x; 0, 1] := by
  refine toGL_val ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
  simp [Matrix.det_fin_two_of]

lemma antidiagonal_two_apply_zero_zero : (SymplecticTransfer.Jn 2 ℝ).val 0 0 = 0 := by rw [SymplecticTransfer.Jn_val]; simp [Fin.rev]
lemma antidiagonal_two_apply_zero_one : (SymplecticTransfer.Jn 2 ℝ).val 0 1 = 1 := by rw [SymplecticTransfer.Jn_val]; simp [Fin.rev]
lemma antidiagonal_two_apply_one_zero : (SymplecticTransfer.Jn 2 ℝ).val 1 0 = 1 := by rw [SymplecticTransfer.Jn_val]; simp [Fin.rev]
lemma antidiagonal_two_apply_one_one : (SymplecticTransfer.Jn 2 ℝ).val 1 1 = 0 := by rw [SymplecticTransfer.Jn_val]; simp [Fin.rev]

lemma whittaker_unipotent_mul₄ (κ : ℕ) (r x : ℝ) (g : GL (Fin 2) ℝ) :
    W0 κ r (toGL !![1, x; 0, 1] * g) = cexp (2 * Real.pi * I * x) * W0 κ r g := by
  unfold W0
  rw [← Wf_n]
  simp only [mul_ent, n_val]
  simp

lemma whittaker_scalar_mul (κ : ℕ) (r : ℝ) (z : ℝˣ) (g : GL (Fin 2) ℝ) :
    W0 κ r (Matrix.GeneralLinearGroup.scalar _ z * g) =
      ((SignType.sign (z : ℝ) : ℝ) : ℂ) ^ κ * ((|(z : ℝ)| : ℝ) : ℂ) ^ (2 * r * I) * W0 κ r g := by
  unfold W0
  rw [← Wf_sc _ _ _ _ _ _ z.ne_zero]
  simp only [mul_ent, Matrix.GeneralLinearGroup.coe_scalar]
  simp [Matrix.scalar_apply]

lemma whittaker_diagonal_mul (κ : ℕ) (r : ℝ) {x : ℝ} (hx : x ≠ 0) (g : GL (Fin 2) ℝ) :
    W0 κ r (d1 x * g) = DiscreteSeriesWhittaker κ r (x * g.val 0 0) (x * g.val 0 1) (g.val 1 0) (g.val 1 1) := by
  unfold W0
  simp only [mul_ent, d1_val hx]
  simp

lemma whittaker_weyl_diagonal_mul (κ : ℕ) (r : ℝ) {x : ℝ} (hx : x ≠ 0) (g : GL (Fin 2) ℝ) :
    W0 κ r (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹ * g) = DiscreteSeriesWhittaker κ r (g.val 1 0) (g.val 1 1) (g.val 0 0 / x) (g.val 0 1 / x) := by
  unfold W0
  simp only [mul_assoc, mul_ent _ (d1 x⁻¹ * g), mul_ent (d1 x⁻¹), d1_val (inv_ne_zero hx), antidiagonal_two_apply_zero_zero, antidiagonal_two_apply_zero_one, antidiagonal_two_apply_one_zero, antidiagonal_two_apply_one_one]
  simp [div_eq_inv_mul]

lemma continuous_whittaker₂ (κ : ℕ) (r : ℝ) : Continuous (W0 κ r) := by
  have h (i j : Fin 2) : Continuous fun g : GL (Fin 2) ℝ => g.val i j := Units.continuous_val.matrix_elem i j
  exact Wf_cont κ r (h 0 0) (h 0 1) (h 1 0) (h 1 1) gl2_real_det_ne_zero

lemma hG_ent (g : GL (Fin 2) ℝ) : ∀ i j : Fin 2, |g.val i j| ≤ hG g ∧ |(g⁻¹).val i j| ≤ hG g := by
  unfold hG
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  have h (a b : Fin 2) := abs_nonneg (g.val a b)
  have h' (a b : Fin 2) := abs_nonneg ((g⁻¹).val a b)
  simp only [Fin.forall_fin_two]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
    linarith [h 0 0, h 0 1, h 1 0, h 1 1, h' 0 0, h' 0 1, h' 1 0, h' 1 1]

lemma hG_one (g : GL (Fin 2) ℝ) : 1 ≤ hG g := by
  unfold hG
  have : 0 ≤ ∑ i, ∑ j, (‖g.val i j‖ + ‖(g⁻¹).val i j‖) := by positivity
  linarith

lemma hG_mul (g h : GL (Fin 2) ℝ) : hG (g * h) ≤ 2 * hG h * hG g := by
  have hH := hG_one h
  have hg := hG_one g
  have e1 (i j : Fin 2) : |(g * h).val i j| ≤ hG h * (|g.val i 0| + |g.val i 1|) := by
    rw [mul_ent]
    have a0 := (hG_ent h 0 j).1
    have a1 := (hG_ent h 1 j).1
    calc _ ≤ |g.val i 0 * h.val 0 j| + |g.val i 1 * h.val 1 j| := abs_add_le _ _
      _ = |g.val i 0| * |h.val 0 j| + |g.val i 1| * |h.val 1 j| := by rw [abs_mul, abs_mul]
      _ ≤ |g.val i 0| * hG h + |g.val i 1| * hG h := by gcongr
      _ = _ := by ring
  have e2 (i j : Fin 2) : |((g * h)⁻¹).val i j| ≤ hG h * (|(g⁻¹).val 0 j| + |(g⁻¹).val 1 j|) := by
    rw [mul_inv_rev, mul_ent]
    have a0 := (hG_ent h i 0).2
    have a1 := (hG_ent h i 1).2
    calc _ ≤ |(h⁻¹).val i 0 * (g⁻¹).val 0 j| + |(h⁻¹).val i 1 * (g⁻¹).val 1 j| := abs_add_le _ _
      _ = |(h⁻¹).val i 0| * |(g⁻¹).val 0 j| + |(h⁻¹).val i 1| * |(g⁻¹).val 1 j| := by rw [abs_mul, abs_mul]
      _ ≤ hG h * |(g⁻¹).val 0 j| + hG h * |(g⁻¹).val 1 j| := by gcongr
      _ = _ := by ring
  have hs : hG g = 1 + (|g.val 0 0| + |(g⁻¹).val 0 0| + (|g.val 0 1| + |(g⁻¹).val 0 1|) +
      (|g.val 1 0| + |(g⁻¹).val 1 0| + (|g.val 1 1| + |(g⁻¹).val 1 1|))) := by
    unfold hG
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  have hs' : hG (g * h) = 1 + (|(g * h).val 0 0| + |((g * h)⁻¹).val 0 0| + (|(g * h).val 0 1| + |((g * h)⁻¹).val 0 1|) +
      (|(g * h).val 1 0| + |((g * h)⁻¹).val 1 0| + (|(g * h).val 1 1| + |((g * h)⁻¹).val 1 1|))) := by
    unfold hG
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  rw [hs']
  have := e1 0 0; have := e1 0 1; have := e1 1 0; have := e1 1 1
  have := e2 0 0; have := e2 0 1; have := e2 1 0; have := e2 1 1
  have hS : hG h * (hG g - 1) * 2 ≥ 0 := by
    have : 0 ≤ hG g - 1 := by linarith
    positivity
  nlinarith

lemma q_bd (g : GL (Fin 2) ℝ) :
    (g.val 1 0 ^ 2 + g.val 1 1 ^ 2) / |g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0| ≤ hG g ^ 2 * 2 := by
  have hD := gl2_real_det_ne_zero g
  have m : ∀ i j, g.val i 0 * (g⁻¹).val 0 j + g.val i 1 * (g⁻¹).val 1 j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    rw [← mul_ent]
    simp
  have m00 := m 0 0
  have m10 := m 1 0
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by norm_num)] at m00 m10
  have b1 := (hG_ent g 1 0).1
  have b2 := (hG_ent g 1 1).1
  have b3 := (hG_ent g⁻¹ 0 0).1
  have b3' := (hG_ent g 0 0).2
  have b4 := (hG_ent g 1 0).2
  have hp := hG_one g
  set a := g.val 0 0
  set b := g.val 0 1
  set c := g.val 1 0
  set d := g.val 1 1
  set e := (g⁻¹).val 0 0
  set k := (g⁻¹).val 1 0
  set D := a * d - b * c with hDd
  have hk : D * k = -c := by rw [hDd]; linear_combination a * m10 - c * m00
  have he : D * e = d := by rw [hDd]; linear_combination d * m00 - b * m10
  have hq : c ^ 2 + d ^ 2 = D * (d * e - c * k) := by linear_combination (-d) * he + c * hk
  have hX : |d * e - c * k| ≤ hG g ^ 2 * 2 := by
    calc |d * e - c * k| ≤ |d * e| + |c * k| := abs_sub _ _
      _ = |d| * |e| + |c| * |k| := by rw [abs_mul, abs_mul]
      _ ≤ hG g * hG g + hG g * hG g := by gcongr
      _ = _ := by ring
  have hDa : 0 < |D| := abs_pos.2 hD
  rw [div_le_iff₀ hDa, hq]
  calc D * (d * e - c * k) ≤ |D * (d * e - c * k)| := le_abs_self _
    _ = |d * e - c * k| * |D| := by rw [abs_mul, mul_comm]
    _ ≤ _ := by gcongr

lemma dkR : dk ℝ = 1 := by simp [dk]

lemma one_q (g h : GL (Fin 2) ℝ) :
    1 + ((g * h).val 1 0 ^ 2 + (g * h).val 1 1 ^ 2) /
        |(g * h).val 0 0 * (g * h).val 1 1 - (g * h).val 0 1 * (g * h).val 1 0| ≤ 12 * hG h ^ 2 * hG g ^ 2 := by
  have h1 := q_bd (g * h)
  have h2 := hG_mul g h
  have h3 := hG_one (g * h)
  have h4 : hG (g * h) ^ 2 ≤ (2 * hG h * hG g) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  nlinarith

end BaseChangeAndInduction.DiscreteSeriesGammaIntegrals
end
end
section
open Complex MeasureTheory Filter Set Topology
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open DiscreteSeriesGammaIntegrals

theorem dsr : DSR := by
  intro l r ω hω
  refine ⟨Set.range fun h => SymplecticTransfer.rt h (W0 (l.natAbs + 1) r), I, I_ne_zero, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨h, rfl⟩ g
      exact ⟨g * h, by ext x; simp [SymplecticTransfer.rt, mul_assoc]⟩
    · rintro _ ⟨h, rfl⟩
      exact (continuous_whittaker₂ _ r).comp (continuous_mul_const h)
    · rintro _ ⟨h, rfl⟩ x g
      change W0 _ r (toGL !![1, x; 0, 1] * g * h) = _ * W0 _ r (g * h)
      rw [mul_assoc, whittaker_unipotent_mul₄]
      simp [dkR]
    · rintro _ ⟨h, rfl⟩ z g
      change W0 _ r (Matrix.GeneralLinearGroup.scalar _ z * g * h) = _ * W0 _ r (g * h)
      rw [mul_assoc, whittaker_scalar_mul, hω z]
      rfl
    · refine ⟨_, ⟨1, rfl⟩, ?_⟩
      change W0 _ r (1 * 1) ≠ 0
      have e : W0 (l.natAbs + 1) r (1 * 1) = DiscreteSeriesWhittaker (l.natAbs + 1) r 1 0 0 1 := by simp [DiscreteSeriesGammaIntegrals.W0]
      rw [e]
      intro h0
      have h1 := Wf_norm (l.natAbs + 1) r (a := 1) (b := 0) (c := 0) (d := 1) (by norm_num)
      rw [h0, norm_zero] at h1
      have h2 : 0 < (((1 : ℝ) * 1 - 0 * 0) / (0 ^ 2 + 1 ^ 2)) ^ (((l.natAbs + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-(2 * Real.pi * ((1 * 1 - 0 * 0) / (0 ^ 2 + 1 ^ 2)))) := by positivity
      linarith
    · rintro _ ⟨h, rfl⟩
      refine ⟨0, fun N => ⟨((l.natAbs + 1 + N).factorial * Real.exp 1) * (12 * hG h ^ 2) ^ N, 2 * N, fun x g hx => ?_⟩⟩
      change ‖W0 _ r (d1 x * g * h)‖ * ‖x‖ ^ 0 * (1 + ‖x‖) ^ N ≤ _
      rw [mul_assoc (d1 x), whittaker_diagonal_mul _ _ hx, pow_zero, mul_one]
      refine (Wf_bd _ N r (gl2_real_det_ne_zero (g * h)) hx).trans ?_
      rw [pow_mul, mul_assoc _ ((12 * hG h ^ 2) ^ N), ← mul_pow]
      have h1 := one_q g h
      gcongr
    · rintro _ ⟨h, rfl⟩ σ hσ
      refine (Wf_int (κ := l.natAbs + 1) (by omega) r (gl2_real_det_ne_zero h) hσ).congr ?_
      have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with x hx
      change _ = ‖W0 _ r (d1 x * h)‖ * _
      rw [whittaker_diagonal_mul _ _ hx, dkR]
      simp only [one_mul]
  · rintro e t _ ⟨h, rfl⟩ s h0 h1
    obtain ⟨ε, hε, hp⟩ := exists_eps (gl2_real_det_ne_zero h)
    have ae0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    have hL : Zk (fun x => SymplecticTransfer.rt h (W0 (l.natAbs + 1) r) (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) (chR e (-(t * I))) (1 - s) =
        ∫ x : ℝ, DiscreteSeriesWhittaker (l.natAbs + 1) r (h.val 1 0) (h.val 1 1) (h.val 0 0 / x) (h.val 0 1 / x) * cR e (-(t * I)) x *
          ((‖x‖ : ℝ) : ℂ) ^ (1 - s - 1 / 2 - 1) := by
      unfold Zk
      refine integral_congr_ae ?_
      filter_upwards [ae0] with x hx
      change W0 _ r (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹ * h) * _ * _ = _
      rw [whittaker_weyl_diagonal_mul _ _ hx, dkR]
      simp only [ofReal_one, one_mul]
      rfl
    have hR : Zk (fun x => SymplecticTransfer.rt h (W0 (l.natAbs + 1) r) (d1 x)) (chR e (t * I)) s =
        ∫ x : ℝ, DiscreteSeriesWhittaker (l.natAbs + 1) r (x * h.val 0 0) (x * h.val 0 1) (h.val 1 0) (h.val 1 1) * cR e (t * I) x *
          ((‖x‖ : ℝ) : ℂ) ^ (s - 1 / 2 - 1) := by
      unfold Zk
      refine integral_congr_ae ?_
      filter_upwards [ae0] with x hx
      change W0 _ r (d1 x * h) * _ * _ = _
      rw [whittaker_diagonal_mul _ _ hx, dkR]
      simp only [ofReal_one, one_mul]
      rfl
    rw [hL, hR, discreteSeriesWhittaker_functional_equation l.natAbs e r t s hε hp h0 (by simpa using h1)]
    congr 1
    have hc : chR e (t * I) (-1) = (-1) ^ e := by
      simp [chR]
    have hg : gC l ((r + t) * I) s = I ^ l.natAbs * (Gammaℂ ((l.natAbs : ℂ) / 2 + 1 - (s + (r + t) * I)) /
        Gammaℂ (s + (r + t) * I + (l.natAbs : ℂ) / 2)) := by
      unfold gC RankinSelbergTheory.iC
      rw [show 1 - s - (r + t) * I + (l.natAbs : ℂ) / 2 = (l.natAbs : ℂ) / 2 + 1 - (s + (r + t) * I) by ring]
      simp only [div_eq_mul_inv, inv_inv]
      ring
    rw [hc]
    beta_reduce
    rw [hg]
    ring

end BaseChangeAndInduction
end
end
section
open NumberField Complex
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.ArchimedeanEmbeddingFactors
open AutomorphicRepresentationsGL BaseChangeAndInduction BaseChangeAndInduction.QuadraticCharacterInduction
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem gammaC_neg_weight (l : ℤ) (u s : ℂ) : gC (-l) u s = gC l u s := by
  simp [gC, RankinSelbergTheory.iC, Int.natAbs_neg]

theorem emb_re (μ : Hecke K) (w : RP K) {e : ℕ} {u : ℂ} (h : ∀ x, (μ.re w x : ℂ) = chR e u x) (z : ℂˣ) :
    (μ.χ (iE w.1.embedding z) : ℂ) = chC 0 u z := by
  have p : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
  rw [iE, embeddingCases_real, ← re_eq, h]
  show chR _ _ (Complex.normSq z) = _
  rw [chR, chC, sign_pos p, abs_of_pos p, Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero (by simp),
    Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (by positivity), Real.log_pow]
  simp; congr 1; ring

theorem emb_co (μ : Hecke K) (w : CP K) {l : ℤ} {u : ℂ} (h : ∀ x, (μ.co w x : ℂ) = chC l u x) (z : ℂˣ) :
    (μ.χ (iE w.1.embedding z) : ℂ) = chC l u z := by
  rw [iE, embeddingCases_complex, ← co_eq, h]

theorem hecke_conj_embedding_eq (μ : Hecke K) (w : CP K) {l : ℤ} {u : ℂ} (h : ∀ x, (μ.co w x : ℂ) = chC l u x) (z : ℂˣ) :
    (μ.χ (iE (conjugation₂ w.1.embedding) z) : ℂ) = chC (-l) u z := by
  rw [iE, embeddingCases_conj, ← co_eq, h, unitsConj_val, Loc.chC_conj _ _ z.ne_zero]

theorem emb_data {μ : Hecke K} {e : RP K → ℕ} {t : RP K → ℝ} {l : CP K → ℤ} {r : CP K → ℝ}
    (h1 : ∀ w x, (μ.re w x : ℂ) = chR (e w) (t w * I) x) (h2 : ∀ w x, (μ.co w x : ℂ) = chC (l w) (r w * I) x)
    (φ : K →+* ℂ) :
    ∃ (A : ℤ) (B : ℝ), ∀ z : ℂˣ, (μ.χ (iE φ z) : ℂ) = chC A (B * I) z := by
  rcases emb_tri φ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨0, t w, emb_re μ w (h1 w)⟩
  · exact ⟨l w, r w, emb_co μ w (h2 w)⟩
  · exact ⟨-l w, r w, hecke_conj_embedding_eq μ w (h2 w)⟩

def complexPlaceOfEmbedding [IsTotallyComplex L] (σ : L →+* ℂ) : CP L := ⟨InfinitePlace.mk σ, IsTotallyComplex.isComplex _⟩

theorem gC_cpl_eq_of_eq_chC [IsTotallyComplex L] {μ : Hecke L} {l : CP L → ℤ} {r : CP L → ℝ}
    (h : ∀ w x, (μ.co w x : ℂ) = chC (l w) (r w * I) x) {σ : L →+* ℂ} {A : ℤ} {u : ℂ}
    (hσ : ∀ z : ℂˣ, (μ.χ (iE σ z) : ℂ) = chC A u z) (s : ℂ) :
    gC (l (complexPlaceOfEmbedding σ)) (r (complexPlaceOfEmbedding σ) * I) s = gC A u s := by
  have hw : (complexPlaceOfEmbedding σ).1 = InfinitePlace.mk σ := rfl
  rcases InfinitePlace.embedding_mk_eq σ with e | e
  · have e' : (complexPlaceOfEmbedding σ).1.embedding = σ := by rw [hw, e]
    obtain ⟨h1, h2⟩ := complexCharacter_injective fun z : ℂˣ => (emb_co μ (complexPlaceOfEmbedding σ) (h _) z).symm.trans
      ((congrArg (fun φ => (μ.χ (iE φ z) : ℂ)) e').trans (hσ z))
    rw [h1, h2]
  · have e' : σ = conjugation₂ (complexPlaceOfEmbedding σ).1.embedding := by
      rw [hw, e]; exact (embeddingConj_embeddingConj σ).symm
    obtain ⟨h1, h2⟩ := complexCharacter_injective fun z : ℂˣ => (hecke_conj_embedding_eq μ (complexPlaceOfEmbedding σ) (h _) z).symm.trans
      ((congrArg (fun φ => (μ.χ (iE φ z) : ℂ)) e'.symm).trans (hσ z))
    rw [h2, ← gammaC_neg_weight, h1]

variable [Algebra K L]

theorem res_re' [IsTotallyComplex L] (χ : Hecke L) (u : RP K) {σ : L →+* ℂ}
    (hσ : ovE L u.1.embedding = {σ, conjugation₂ σ}) (y) : (res χ).re u y = χ.χ (iE σ (uR y)) := by
  rw [re_eq, res_apply]
  congr 1
  refine idele_ext_embeddingComponent (fun σ' => ?_) (by rw [iI_snd_eq_map_incF, iE_snd_eq_one]; exact map_one _)
  rw [ecp_iI_eq_ecp_comp, embeddingComponent_iR, embeddingComponent_iE]
  have hne := conj_ne_of_isTotallyComplex σ
  by_cases h : σ'.comp (algebraMap K L) = u.1.embedding
  · rw [if_pos h]
    have : σ' ∈ ovE L u.1.embedding := mem_embeddingsAbove.2 h
    rw [hσ, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [if_pos rfl, if_neg hne.symm, mul_one]
    · rw [if_neg hne, if_pos rfl, one_mul, uC_uR_eq_uR]
  · rw [if_neg h]
    have : σ' ∉ ovE L u.1.embedding := fun m => h (mem_embeddingsAbove.1 m)
    rw [hσ, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    rw [if_neg this.1, if_neg this.2, one_mul]

theorem res_co' (χ : Hecke L) (u : CP K) {σ₁ σ₂ : L →+* ℂ} (h12 : σ₁ ≠ σ₂)
    (hσ : ovE L u.1.embedding = {σ₁, σ₂}) (z) : (res χ).co u z = χ.χ (iE σ₁ z) * χ.χ (iE σ₂ z) := by
  set τ := u.1.embedding
  have hτ : conjugation₂ τ ≠ τ := embeddingConj_complex_ne u
  rw [co_eq, res_apply, ← map_mul]
  congr 1
  refine idele_ext_embeddingComponent (fun σ' => ?_) (by rw [iI_snd_eq_map_incF, Prod.snd_mul, iE_snd_eq_one, iE_snd_eq_one]; exact (map_one _).trans (mul_one 1).symm)
  rw [ecp_iI_eq_ecp_comp, embeddingComponent_iC, embeddingComponent_mul, embeddingComponent_iE, embeddingComponent_iE]
  have m1 : σ₁ ∈ ovE L τ := hσ ▸ Finset.mem_insert_self _ _
  have m2 : σ₂ ∈ ovE L τ := hσ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have c1 := mem_embeddingsAbove.1 (conj_mem_embeddingsAbove m1)
  have c2 := mem_embeddingsAbove.1 (conj_mem_embeddingsAbove m2)
  rw [mem_embeddingsAbove] at m1 m2
  by_cases hA : σ'.comp (algebraMap K L) = τ
  · have : σ' ∈ ovE L τ := mem_embeddingsAbove.2 hA
    rw [hσ, Finset.mem_insert, Finset.mem_singleton] at this
    have hC : σ'.comp (algebraMap K L) ≠ conjugation₂ τ := fun h => hτ (h.symm.trans hA)
    have n1 : σ' ≠ conjugation₂ σ₁ := fun h => hτ (c1.symm.trans (by rw [← h]; exact hA))
    have n2 : σ' ≠ conjugation₂ σ₂ := fun h => hτ (c2.symm.trans (by rw [← h]; exact hA))
    rw [if_pos hA, if_neg hC, mul_one, if_neg n1, if_neg n2, mul_one, mul_one]
    rcases this with e | e
    · rw [if_pos e, if_neg (fun h : σ' = σ₂ => h12 (e.symm.trans h)), mul_one]
    · rw [if_neg (fun h : σ' = σ₁ => h12 (h.symm.trans e)), if_pos e, one_mul]
  · have n1 : σ' ≠ σ₁ := fun h => hA (by rw [h]; exact m1)
    have n2 : σ' ≠ σ₂ := fun h => hA (by rw [h]; exact m2)
    by_cases hC : σ'.comp (algebraMap K L) = conjugation₂ τ
    · have : conjugation₂ σ' ∈ ovE L τ := by
        have := conj_mem_embeddingsAbove (mem_embeddingsAbove.2 hC); rwa [embeddingConj_embeddingConj] at this
      rw [hσ, Finset.mem_insert, Finset.mem_singleton] at this
      rw [if_neg hA, if_pos hC, one_mul, if_neg n1, if_neg n2, one_mul, one_mul]
      rcases this with e | e
      · have e' : σ' = conjugation₂ σ₁ := by rw [← e, embeddingConj_embeddingConj]
        rw [if_pos e', if_neg (fun h : σ' = conjugation₂ σ₂ => h12 (by rw [← embeddingConj_embeddingConj σ₁, ← e', h, embeddingConj_embeddingConj])), mul_one]
      · have e' : σ' = conjugation₂ σ₂ := by rw [← e, embeddingConj_embeddingConj]
        rw [if_neg (fun h : σ' = conjugation₂ σ₁ => h12 (by rw [← embeddingConj_embeddingConj σ₁, ← h, e', embeddingConj_embeddingConj])), if_pos e', one_mul]
    · have n3 : σ' ≠ conjugation₂ σ₁ := fun h => hC (by rw [h]; exact c1)
      have n4 : σ' ≠ conjugation₂ σ₂ := fun h => hC (by rw [h]; exact c2)
      rw [if_neg hA, if_neg hC, if_neg n1, if_neg n2, if_neg n3, if_neg n4]; simp

theorem comap_mk_of_mem_embeddingsOver {u : InfinitePlace K} {σ : L →+* ℂ} (h : σ ∈ ovE L u.embedding) :
    (InfinitePlace.mk σ).comap (algebraMap K L) = u := by
  rw [InfinitePlace.comap_mk, mem_embeddingsAbove.1 h, u.mk_embedding]

theorem exists_embedding_over_mk_eq (w : InfinitePlace L) : ∃ σ ∈ ovE L (w.comap (algebraMap K L)).embedding, InfinitePlace.mk σ = w := by
  have e : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) =
      InfinitePlace.mk (w.comap (algebraMap K L)).embedding := by
    rw [InfinitePlace.mk_embedding, ← InfinitePlace.comap_mk, w.mk_embedding]
  rcases InfinitePlace.mk_eq_iff.1 e with h | h
  · exact ⟨w.embedding, mem_embeddingsAbove.2 h, w.mk_embedding⟩
  · exact ⟨conjugation₂ w.embedding, mem_embeddingsAbove.2 h, by rw [mk_embeddingConj, w.mk_embedding]⟩

theorem prod_reg [IsTotallyComplex L] (F : CP L → ℂ) (σR : RP K → L →+* ℂ) (σ₁ σ₂ : CP K → L →+* ℂ)
    (hR : ∀ u, ovE L u.1.embedding = {σR u, conjugation₂ (σR u)}) (h12 : ∀ u, σ₁ u ≠ σ₂ u)
    (hC : ∀ u, ovE L u.1.embedding = {σ₁ u, σ₂ u}) :
    ∏ w, F w = (∏ u, F (complexPlaceOfEmbedding (σR u))) * ∏ u, (F (complexPlaceOfEmbedding (σ₁ u)) * F (complexPlaceOfEmbedding (σ₂ u))) := by
  let g : RP K ⊕ CP K × Bool → CP L := fun x => match x with
    | .inl a => complexPlaceOfEmbedding (σR a)
    | .inr (b, true) => complexPlaceOfEmbedding (σ₁ b)
    | .inr (b, false) => complexPlaceOfEmbedding (σ₂ b)
  let base : RP K ⊕ CP K × Bool → InfinitePlace K := fun x => match x with
    | .inl a => a.1
    | .inr (b, _) => b.1
  have mR : ∀ u, σR u ∈ ovE L u.1.embedding := fun u => by rw [hR]; exact Finset.mem_insert_self _ _
  have m1 : ∀ u, σ₁ u ∈ ovE L u.1.embedding := fun u => by rw [hC]; exact Finset.mem_insert_self _ _
  have m2 : ∀ u, σ₂ u ∈ ovE L u.1.embedding := fun u => by
    rw [hC]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb : ∀ x, (g x).1.comap (algebraMap K L) = base x := by
    rintro (a | ⟨b, _ | _⟩)
    · exact comap_mk_of_mem_embeddingsOver (mR a)
    · exact comap_mk_of_mem_embeddingsOver (m2 b)
    · exact comap_mk_of_mem_embeddingsOver (m1 b)
  have ne12 : ∀ b, InfinitePlace.mk (σ₁ b) ≠ InfinitePlace.mk (σ₂ b) := fun b e => by
    rcases InfinitePlace.mk_eq_iff.1 e with h | h
    · exact h12 b h
    · have c1 : (conjugation₂ (σ₁ b)).comp (algebraMap K L) = conjugation₂ b.1.embedding := mem_embeddingsAbove.1 (conj_mem_embeddingsAbove (m1 b))
      have c2 := mem_embeddingsAbove.1 (m2 b)
      exact embeddingConj_complex_ne b (c1.symm.trans ((congrArg (fun φ : L →+* ℂ => φ.comp (algebraMap K L)) h).trans c2))
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      have hxy : base x = base y := by rw [← hb, ← hb, e]
      rcases x with a | ⟨b, _ | _⟩ <;> rcases y with a' | ⟨b', _ | _⟩
      · exact congrArg _ (Subtype.ext hxy)
      · exact absurd hxy (rc_ne _ _)
      · exact absurd hxy (rc_ne _ _)
      · exact absurd hxy.symm (rc_ne _ _)
      · have : b = b' := Subtype.ext hxy
        subst this; rfl
      · have : b = b' := Subtype.ext hxy
        subst this; exact absurd (congrArg Subtype.val e).symm (ne12 b)
      · exact absurd hxy.symm (rc_ne _ _)
      · have : b = b' := Subtype.ext hxy
        subst this; exact absurd (congrArg Subtype.val e) (ne12 b)
      · have : b = b' := Subtype.ext hxy
        subst this; rfl
    · intro w
      obtain ⟨σ, hσ, e⟩ := exists_embedding_over_mk_eq (K := K) w.1
      rcases InfinitePlace.isReal_or_isComplex (w.1.comap (algebraMap K L)) with h | h
      · have := hR ⟨_, h⟩
        rw [this, Finset.mem_insert, Finset.mem_singleton] at hσ
        refine ⟨.inl ⟨_, h⟩, Subtype.ext ?_⟩
        rcases hσ with rfl | rfl
        · exact e
        · exact (mk_embeddingConj _).symm.trans e
      · have := hC ⟨_, h⟩
        rw [this, Finset.mem_insert, Finset.mem_singleton] at hσ
        rcases hσ with rfl | rfl
        · exact ⟨.inr (⟨_, h⟩, true), Subtype.ext e⟩
        · exact ⟨.inr (⟨_, h⟩, false), Subtype.ext e⟩
  rw [← bij.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, g]
end AutomorphicTensorProduct.ArchimedeanEmbeddingFactors
end
end
section
open NumberField Complex
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.QuadraticCharacterInduction ArchimedeanEmbeddingFactors

theorem ArchimedeanEmbeddingFactors.pow_sign {ε : ℂ} (h : ε * ε = 1) (a : ℤ) : ε ^ a = ε ^ a.natAbs := by
  have h0 : ε ≠ 0 := fun e => by simp [e] at h
  have hi : ε⁻¹ = ε := inv_eq_of_mul_eq_one_left h
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, hi]

theorem ArchimedeanEmbeddingFactors.complex_character_real_mul_sign (a : ℤ) (b : ℝ) (y : ℝˣ) :
    chC a (b * I) ((y : ℝ) : ℂ) * chR 1 0 y = chR (a.natAbs + 1) (2 * b * I) y := by
  have y0 : (y : ℝ) ≠ 0 := y.ne_zero
  have a0 : 0 < |(y : ℝ)| := abs_pos.2 y0
  have n : ‖((y : ℝ) : ℂ)‖ = |(y : ℝ)| := by simp
  have d : (((y : ℝ) : ℂ) / ((|(y : ℝ)| : ℝ) : ℂ)) = ((SignType.sign (y : ℝ) : ℝ) : ℂ) := by
    have yc : ((y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 y0
    rcases lt_or_gt_of_ne y0 with h | h
    · have g : ((SignType.sign (y : ℝ) : ℝ)) = -1 := by rw [sign_neg h]; simp
      rw [abs_of_neg h, g]; push_cast; field_simp
    · have g : ((SignType.sign (y : ℝ) : ℝ)) = 1 := by rw [sign_pos h]; simp
      rw [abs_of_pos h, g]; push_cast; field_simp
  have s2 : ((SignType.sign (y : ℝ) : ℝ) : ℂ) * ((SignType.sign (y : ℝ) : ℝ) : ℂ) = 1 := by
    rcases lt_or_gt_of_ne y0 with h | h
    · rw [sign_neg h]; simp
    · rw [sign_pos h]; simp
  rw [chC, chR, chR, n, d, ArchimedeanEmbeddingFactors.pow_sign s2, Complex.cpow_zero, pow_succ _ a.natAbs, pow_one, mul_one,
    show (2 : ℂ) * (b * I) = 2 * b * I by ring]
  ring

theorem ArchimedeanEmbeddingFactors.eta_co {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
    (C : CycExt k k' 2 s σ η) (u : CP k) (z : ℂˣ) : (η.co u z : ℂ) = 1 := by
  obtain ⟨χ, hker, ha⟩ := C.eta
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hc : Continuous χ := cont_fin (N := k') inferInstance fun g hg => (hker g).2 hg
  have two : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by decide
  have h2 : ∀ g, χ g ^ 2 = 1 := fun g => by
    rw [← map_pow]
    exact (hker _).2 ((hξ _).1 (by rw [map_pow]; exact two _))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (n := 2) (by norm_num)
  have y0 : y ≠ 0 := fun e => z.ne_zero (by rw [← hy, e]; simp)
  have e : z = Units.mk0 y y0 ^ 2 := Units.ext (by simpa using hy.symm)
  have hp := ha.pow hc 2 h2 (iC u (Units.mk0 y y0))
  rw [e, map_pow, co_eq, hp]; rfl

theorem archimedean_family_holds : InfFam := by
  intro k k' _ _ s σ η C tc χ hχ
  letI := (incl C.le).toAlgebra
  haveI := tc
  have h2 : Module.finrank k k' = 2 := AutomorphicTensorProduct.finrank_cyc C Nat.prime_two
  obtain ⟨_, _, _, _, hat⟩ := (tate_thesis_unitary_hecke k' χ hχ).1
  choose A B hAB using ArchimedeanEmbeddingFactors.emb_data hat.1 hat.2
  choose σR hR using fun u : RP k => embeddingsAbove_real (L := k') h2 (embeddingConj_real u)
  choose σ₁ σ₂ h12 hC using fun u : CP k => Finset.card_eq_two.1 (card_embeddingsAbove (L := k') h2 u.1.embedding)
  have ωR : ∀ u (y : ℝˣ), ((inducedCentralCharacter C χ).re u y : ℂ) = chR ((A (σR u)).natAbs + 1) (2 * B (σR u) * I) y := fun u y => by
    have e : (inducedCentralCharacter C χ).re u y = (res χ).re u y * η.re u y := rfl
    rw [e, Units.val_mul, ArchimedeanEmbeddingFactors.res_re' χ u (hR u) y, hAB, eta_re C u y]
    exact ArchimedeanEmbeddingFactors.complex_character_real_mul_sign _ _ y
  have ωC : ∀ u (z : ℂˣ), ((inducedCentralCharacter C χ).co u z : ℂ) =
      chC (A (σ₁ u) + A (σ₂ u)) (B (σ₁ u) * I + B (σ₂ u) * I) z := fun u z => by
    have e : (inducedCentralCharacter C χ).co u z = (res χ).co u z * η.co u z := rfl
    rw [e, Units.val_mul, ArchimedeanEmbeddingFactors.res_co' χ u (h12 u) (hC u) z, ArchimedeanEmbeddingFactors.eta_co C u z, mul_one, Units.val_mul, hAB, hAB,
      Loc.chC_mul _ _ _ _ z.ne_zero]
  choose 𝒲R c hc hLR hFR using fun u => dsr (A (σR u)) (B (σR u)) _ (ωR u)
  choose 𝒲C hLC hFC using fun u => psc (A (σ₁ u)) (A (σ₂ u)) (B (σ₁ u) * I) (B (σ₂ u) * I) 0 _ (by simp) (by simp)
    (by norm_num) (ωC u)
  refine ⟨0, 𝒲R, 𝒲C, fun u _ t s => c u * gC (A (σR u)) ((B (σR u) + t) * I) s,
    fun u l t s => gC (A (σ₁ u) + l) (B (σ₁ u) * I + t * I) s * gC (A (σ₂ u) + l) (B (σ₂ u) * I + t * I) s,
    ∏ u, c u, le_rfl, by norm_num, Finset.prod_ne_zero_iff.2 fun u _ => hc u,
    fun u => ⟨hLR u, hFR u⟩, fun u => ⟨hLC u, hFC u⟩, ?_⟩
  intro μ e t l r hμ hat' l' r' hl' s
  have nm : ∀ (φ : k' →+* ℂ) (z : ℂˣ), (((χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)).χ (iE φ z) : ℂˣ) : ℂ) =
      χ.χ (iE φ z) * μ.χ (iE (φ.comp (algebraMap k k')) z) := fun φ z => by
    have e : (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)).χ (iE φ z) = χ.χ (iE φ z) * μ.χ (nmI k (iE φ z)) := rfl
    rw [e, relativeIdeleNorm_embeddingInclusion, Units.val_mul]
  have kR : ∀ u : RP k, gC (l' (ArchimedeanEmbeddingFactors.complexPlaceOfEmbedding (σR u))) (r' (ArchimedeanEmbeddingFactors.complexPlaceOfEmbedding (σR u)) * I) s =
      gC (A (σR u)) ((B (σR u) + t u) * I) s := fun u =>
    ArchimedeanEmbeddingFactors.gC_cpl_eq_of_eq_chC hl' (fun z => by
      have m : σR u ∈ ovE k' u.1.embedding := by rw [hR]; exact Finset.mem_insert_self _ _
      rw [nm, mem_embeddingsAbove.1 m, hAB, ArchimedeanEmbeddingFactors.emb_re μ u (hat'.1 u) z, Loc.chC_mul _ _ _ _ z.ne_zero, add_zero]
      congr 1; ring) s
  have kC : ∀ (u : CP k) (φ : k' →+* ℂ), φ ∈ ovE k' u.1.embedding →
      gC (l' (ArchimedeanEmbeddingFactors.complexPlaceOfEmbedding φ)) (r' (ArchimedeanEmbeddingFactors.complexPlaceOfEmbedding φ) * I) s = gC (A φ + l u) (B φ * I + r u * I) s := fun u φ m =>
    ArchimedeanEmbeddingFactors.gC_cpl_eq_of_eq_chC hl' (fun z => by
      rw [nm, mem_embeddingsAbove.1 m, hAB, ArchimedeanEmbeddingFactors.emb_co μ u (hat'.2 u) z, Loc.chC_mul _ _ _ _ z.ne_zero]) s
  rw [ArchimedeanEmbeddingFactors.prod_reg (fun w => gC (l' w) (r' w * I) s) σR σ₁ σ₂ hR h12 hC, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  · exact Finset.prod_congr rfl fun u _ => (kR u).symm
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [kC u _ (by rw [hC]; exact Finset.mem_insert_self _ _),
      kC u _ (by rw [hC]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
end AutomorphicTensorProduct
end
end
