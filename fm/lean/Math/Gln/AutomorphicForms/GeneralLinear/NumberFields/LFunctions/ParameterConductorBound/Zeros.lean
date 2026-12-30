import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Laplace

open Filter Complex MeasureTheory Set
open GaussianFoundations GaussianFoundations.Zeros QuaternionForms.Cone
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open Automorphic (IsChar)
open scoped ContDiff Topology

noncomputable section
namespace GeneralLinearForms.B.zeros

theorem swap {μ : Measure ℝ} {F : ℝ → ℝ → ℝ} {a w g : ℝ → ℝ} (ha : Summable a) (hw : Integrable w μ) (hg : Integrable g μ)
    (hF : ∀ x, AEStronglyMeasurable (F x) μ) (hb : ∀ᵐ u ∂μ, ∀ x, |F x u| ≤ a x * w u) (h : ∀ᵐ u ∂μ, ∑' x, F x u ≤ g u) :
    ∑' x, ∫ u, F x u ∂μ ≤ ∫ u, g u ∂μ := by
  have i x : Integrable (F x) μ := (hw.const_mul (a x)).mono' (hF x) (hb.mono fun u h => h x)
  have n x : ∫ u, ‖F x u‖ ∂μ ≤ a x * ∫ u, w u ∂μ := by
    rw [← integral_const_mul]; exact integral_mono_ae (i x).norm (hw.const_mul _) (hb.mono fun u h => h x)
  have := ha.countable_support.to_subtype
  have s : Summable fun x => ∫ u, ‖F x u‖ ∂μ := (ha.mul_right _).of_nonneg_of_le (fun _ => by positivity) n
  rw [← tsum_subtype_eq_of_support_subset (s := a.support) fun x hx h0 => hx (norm_le_zero_iff.1 <| (norm_integral_le_integral_norm _).trans (by simpa [h0] using n x)),
    integral_tsum_of_summable_integral_norm (fun x : a.support => i x) (s.subtype _)]
  refine integral_mono_ae ((hw.const_mul (∑' x : a.support, a x)).mono' ?_ ?_) hg ?_
  · exact (AEMeasurable.tsum fun x : a.support => (hF x).aemeasurable).aestronglyMeasurable
  · exact hb.mono fun u h => tsum_of_norm_bounded ((ha.subtype _).hasSum.mul_right _) fun x => h x
  · filter_upwards [hb, h] with u hb h
    rwa [tsum_subtype_eq_of_support_subset (f := fun x => F x u) (s := a.support) fun x hx h0 => hx (by simpa [h0] using hb x)]

theorem poisson {y : ℝ} (hy : 0 < y) (x : ℝ) : ∫ u in Ioi 0, Real.exp (-y * u) * Real.cos (x * u) = y / (y ^ 2 + x ^ 2) := by
  have h : (-y + x * I : ℂ).re < 0 := by simpa
  have := congrArg re (integral_exp_mul_complex_Ioi h 0)
  rw [← RCLike.re_to_complex, ← integral_re (integrableOn_exp_mul_complex_Ioi h 0)] at this
  simpa [exp_re, div_re, normSq_apply, sq] using this

theorem integral_Ioc_eq_logKernel (x : ℝ) : ∫ y in Ioc (3 / 2) (7 / 2), y / (y ^ 2 + x ^ 2) = lk x := by
  have p {y : ℝ} (hy : y ∈ uIcc (3 / 2) (7 / 2)) : y ^ 2 + x ^ 2 ≠ 0 := by
    rw [uIcc_of_le (by norm_num)] at hy
    have := hy.1
    positivity
  rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Real.log (y ^ 2 + x ^ 2) / 2), lk,
    Real.log_div (by positivity) (by positivity)]
  · norm_num; ring
  · intro y hy
    convert (((hasDerivAt_pow 2 y).add_const (x ^ 2)).log (p hy)).div_const 2 using 1
    norm_num; ring
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun y => p).intervalIntegrable

def test (b : ℝ → ℝ) (t ξ : ℝ) : ℂ := b ξ * exp (-((1 / 2 + t * I) * ξ))
variable {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
include hb in
theorem smooth (t : ℝ) : ContDiff ℝ ∞ (test b t) :=
  (ofRealCLM.contDiff.comp hb).mul ((contDiff_const.mul ofRealCLM.contDiff).neg.cexp)
include hc in
theorem compact (t : ℝ) : HasCompactSupport (test b t) := (hc.comp_left ofReal_zero).mul_right
include hb hc
theorem re_transform (t x : ℝ) : (transform (test b t) (x + t)).re = ∫ ξ, b ξ * Real.cos (x * ξ) := by
  have := (smooth hb t).continuous
  rw [transform, ← RCLike.re_to_complex, ← integral_re (by exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (compact hc t).mul_right)]
  congr; ext ξ
  rw [test, mul_assoc, ← exp_add]
  simp [exp_re]; left; congr; ring
theorem int {h : ℝ → ℝ} (hh : Continuous h) : Integrable fun ξ => b ξ * h ξ := (hb.continuous.mul hh).integrable_of_hasCompactSupport hc.mul_right
theorem pair {h : ℝ → ℝ} (hh : Continuous h) (u : ℝ) : ∫ ξ, (b (ξ - u) + b (ξ + u)) * h ξ = ∫ ξ, b ξ * (h (ξ + u) + h (ξ - u)) := by
  have i1 := int hb hc (h := fun ξ => h (ξ + u)) (by fun_prop)
  have i2 := int hb hc (h := fun ξ => h (ξ - u)) (by fun_prop)
  simp_rw [mul_add, add_mul]
  rw [integral_add i1 i2, ← integral_sub_right_eq_self (fun ξ => b ξ * h (ξ + u)) u, ← integral_add_right_eq_self (fun ξ => b ξ * h (ξ - u)) u, ← integral_add (i1.comp_sub_right u) (i2.comp_add_right u)]
  simp

end zeros
open zeros

theorem s_zeros : St_zeros := ⟨2 * (2 * Real.exp (1 / 2)), fun m B hB hm H => by
  obtain ⟨b, hb⟩ := Zeta.exists_bumps
  have hc k : HasCompactSupport (b k) := isCompact_Icc.of_isClosed_subset isClosed_closure ((hb.4 k).trans Ioc_subset_Icc_self)
  set K := 2 * Real.exp (1 / 2) * B
  set c : ℕ → ℝ → ℝ := fun k x => ∫ ξ, b k ξ * Real.cos (x * ξ)
  have one k (u : ℝ) (hu : 0 < u) : ∑' x, m x * c k x * Real.cos (x * u) ≤ K * Real.exp (u / 2) := by
    have s := hb.1 k
    have := H (fun ξ => b k (ξ - u) + b k (ξ + u)) (by fun_prop) (((hc k).comp_homeomorph (.subRight u)).add ((hc k).comp_homeomorph (.addRight u)))
      fun ξ => add_nonneg (hb.2 k _) (hb.2 k _)
    have e x : m x * ∫ ξ, (b k (ξ - u) + b k (ξ + u)) * Real.cos (x * ξ) = 2 * (m x * c k x * Real.cos (x * u)) := by
      rw [pair s (hc k) (by fun_prop), mul_assoc, mul_left_comm 2, ← integral_mul_const, ← integral_const_mul 2]
      congr; ext ξ
      rw [mul_add x, mul_sub x, Real.cos_add, Real.cos_sub]; ring
    rw [tsum_congr e, tsum_mul_left, pair s (hc k) (by fun_prop)] at this
    have := this.trans (mul_le_mul_of_nonneg_left (integral_mono (g := fun ξ => b k ξ * (4 * Real.exp (1 / 2 + u / 2))) (int s (hc k) (by fun_prop)) (int s (hc k) (by fun_prop)) fun ξ => ?_) hB)
    · rw [integral_mul_const, hb.3, Real.exp_add] at this
      simp only [K]; linarith
    by_cases h : b k ξ = 0
    · simp [h]
    obtain ⟨h0, h1⟩ := hb.4 k (subset_tsupport _ h)
    have : ξ ≤ 1 := h1.trans (div_le_one_of_le₀ (by simp) (by positivity))
    have f (a : ℝ) (h : a ≤ 1 / 2 + u / 2) := Real.exp_le_exp.2 h
    exact mul_le_mul_of_nonneg_left (by linarith [f (-(ξ + u) / 2) (by linarith), f ((ξ + u) / 2) (by linarith), f (-(ξ - u) / 2) (by linarith), f ((ξ - u) / 2) (by linarith)]) (hb.2 k ξ)
  have two k (y : ℝ) (hy : 3 / 2 < y) : ∑' x, m x * c k x * (y / (y ^ 2 + x ^ 2)) ≤ K := by
    obtain ⟨C, hC⟩ := GaussianFoundations.SlidingFunctions.Consequences.transform_decay (smooth (hb.1 k) 0) (compact (hc k) 0)
    have := swap (μ := volume.restrict (Ioi 0)) (F := fun x u => m x * c k x * (Real.exp (-y * u) * Real.cos (x * u))) (hm.mul_right C)
      (exp_neg_integrableOn_Ioi 0 (b := y) (by linarith)) ((integrableOn_exp_neg_Ioi 0).const_mul K) (fun x => by fun_prop) (.of_forall fun u x => ?_)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    · simpa only [integral_const_mul, poisson (y := y) (by linarith), integral_exp_neg_Ioi_zero, mul_one] using this
    · have h : |c k x| ≤ C / (1 + x ^ 2) := by
        rw [le_div_iff₀' (by positivity)]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hC x)
        simpa only [c, ← re_transform (hb.1 k) (hc k) 0, add_zero] using abs_re_le_norm _
      rw [abs_mul, abs_mul, abs_mul, Real.abs_exp, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul (by gcongr) (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) (by positivity) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans h))
    · simp_rw [mul_left_comm _ (Real.exp _), tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (one k u hu) (by positivity)).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      have : 0 < u := hu
      gcongr; nlinarith
  have bd (x y : ℝ) (hy : y ∈ Ioc (3 / 2) (7 / 2)) : |m x * (y / (y ^ 2 + x ^ 2))| ≤ |m x| / (1 + x ^ 2) * (7 / 2) := by
    have := hy.1
    rw [abs_mul, abs_of_pos (a := _ / _) (by positivity), div_mul_eq_mul_div, mul_div_assoc]
    gcongr
    exacts [hy.2, by nlinarith]
  have three (y : ℝ) (hy : y ∈ Ioc (3 / 2) (7 / 2)) : ∑' x, m x * (y / (y ^ 2 + x ^ 2)) ≤ K := by
    refine le_of_tendsto' (tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (hm.mul_right (7 / 2)) (fun x => ?_) (.of_forall fun k x => ?_)) fun k => two k y hy.1
    · have := (continuous_re.tendsto _).comp (hb.tendsto (w := fun ξ => (Real.cos (x * ξ) : ℝ)) (by fun_prop))
      simp only [← ofReal_mul, integral_complex_ofReal, Function.comp_def, ofReal_re, mul_zero, Real.cos_zero] at this
      simpa using (this.const_mul (m x)).mul_const (y / (y ^ 2 + x ^ 2))
    · have : ‖c k x‖ ≤ 1 := hb.3 k ▸ norm_integral_le_of_norm_le ((hb.1 k).continuous.integrable_of_hasCompactSupport (hc k)) (.of_forall fun ξ => by
        rw [norm_mul, Real.norm_of_nonneg (hb.2 k ξ)]; exact mul_le_of_le_one_right (hb.2 k ξ) (Real.abs_cos_le_one _))
      rw [mul_right_comm, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (bd x y hy)
  have := swap (μ := volume.restrict (Ioc (3 / 2) (7 / 2))) (F := fun x y => m x * (y / (y ^ 2 + x ^ 2))) hm (integrable_const (7 / 2)) (integrable_const K)
    (fun x => Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_mem measurableSet_Ioc).mono fun y hy x => bd x y hy) ((ae_restrict_mem measurableSet_Ioc).mono three)
  simp only [integral_const_mul, integral_Ioc_eq_logKernel] at this
  norm_num at this
  rwa [mul_assoc]⟩

end GeneralLinearForms.B
