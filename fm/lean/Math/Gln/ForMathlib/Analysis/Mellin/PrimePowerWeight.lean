import Gln.ForMathlib.Compatibility02.Zeta
later_mathlib

open MeasureTheory Set Complex
open scoped ComplexConjugate

namespace Mellin

noncomputable def trapezoid (q μ : ℝ) : ℝ := 8 * volume.real {l ∈ Ioc 1 (9 / 8) | μ ∈ Ioc l (q * l)}

noncomputable def autocorrelation (q y : ℝ) : ℝ :=
  ∫ μ in Ioi (0 : ℝ), trapezoid q (y * μ) * trapezoid q μ

noncomputable def windowTransform (q : ℝ) (z : ℂ) : ℂ := ∫ x in Ioc 0 (Real.log q), exp (z * x)

noncomputable def trapezoidTransform (q : ℝ) (z : ℂ) : ℂ :=
  8 * (windowTransform q z * windowTransform (9 / 8) (1 + z))

noncomputable def autocorrelationTransform (q : ℝ) (z : ℂ) : ℂ :=
  trapezoidTransform q z * trapezoidTransform q (1 - z)

variable {q s s' y μ : ℝ} {z : ℂ}

theorem trapezoid_nonneg (q μ : ℝ) : 0 ≤ trapezoid q μ :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem autocorrelation_nonneg (q y : ℝ) : 0 ≤ autocorrelation q y :=
  integral_nonneg fun _ => mul_nonneg (trapezoid_nonneg ..) (trapezoid_nonneg ..)

theorem abs_trapezoid_le_one (q μ : ℝ) : |trapezoid q μ| ≤ 1 := by
  grw [abs_of_nonneg (trapezoid_nonneg ..), trapezoid,
    measureReal_mono (sep_subset ..) measure_Ioc_lt_top.ne]
  norm_num

@[fun_prop]
theorem measurable_trapezoid (q : ℝ) : Measurable (trapezoid q) :=
  have pairs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 1 (9 / 8) ∧ p.1 ∈ Ioc p.2 (q * p.2)} := by
    measurability
  (measurable_measure_prodMk_left pairs).ennreal_toReal.const_mul 8

@[fun_prop]
theorem measurable_autocorrelation (q : ℝ) : Measurable (autocorrelation q) := by
  have integrand : StronglyMeasurable fun p : ℝ × ℝ =>
      trapezoid q (p.1 * p.2) * trapezoid q p.2 := by fun_prop
  exact integrand.integral_prod_right'.measurable

theorem mem_of_trapezoid_ne_zero (ne : trapezoid q μ ≠ 0) : μ ∈ Ioc 1 (2 * q) := by
  obtain ⟨l, ⟨one_lt, le⟩, lower, upper⟩ :=
    nonempty_of_measureReal_ne_zero (right_ne_zero_of_mul ne)
  have q_pos : 0 < q :=
    pos_of_mul_pos_left (lower.trans_le upper |>.trans' (by positivity)) (by positivity)
  exact ⟨one_lt.trans lower, by nlinarith⟩

theorem le_of_autocorrelation_ne_zero (ne : autocorrelation q y ≠ 0) : y ≤ 2 * q := by
  obtain ⟨μ, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
  obtain ⟨lower, upper⟩ := mem_of_trapezoid_ne_zero (left_ne_zero_of_mul ne)
  have one_lt : 1 < μ := (mem_of_trapezoid_ne_zero (right_ne_zero_of_mul ne)).1
  have y_pos : 0 < y := pos_of_mul_pos_left (one_pos.trans lower) (by positivity)
  grw [← upper, ← one_lt, mul_one]

theorem autocorrelation_zero : autocorrelation q 0 = 0 := by
  simp [autocorrelation,
    of_not_not fun ne => one_pos.not_gt (mem_of_trapezoid_ne_zero (q := q) ne).1]

theorem integral_trapezoid_mul_trapezoid (hs' : 0 < s') :
    ∫ μ in Ioi (0 : ℝ), trapezoid q (y * μ / s) * trapezoid q (μ / s') =
      s' * autocorrelation q (y / (s / s')) := by
  have arg (μ) : y / (s / s') * (μ / s') = y * μ / s := by field
  simpa [autocorrelation, ← div_eq_mul_inv, arg] using integral_comp_mul_right_Ioi
    (fun μ => trapezoid q (y / (s / s') * μ) * trapezoid q μ) 0 (inv_pos.2 hs')

open ProbabilityTheory in
theorem differentiable_autocorrelationTransform (q : ℝ) :
    Differentiable ℂ (autocorrelationTransform q) := by
  have converges (q) : integrableExpSet id (volume.restrict (Ioc 0 (Real.log q))) = univ :=
    eq_univ_of_forall fun _ => Continuous.integrableOn_Ioc (by fun_prop)
  have entire (q) : Differentiable ℂ (windowTransform q) := fun _ =>
    (analyticAt_complexMGF (X := id) (by simp [converges])).differentiableAt
  unfold autocorrelationTransform trapezoidTransform
  fun_prop

variable (hq : 1 < q)
include hq

theorem windowTransform_eq (hz : z ≠ 0) : windowTransform q z = (q ^ z - 1) / z := by
  have pos := one_pos.trans hq
  simp [windowTransform, ← intervalIntegral.integral_of_le (Real.log_nonneg hq.le),
    integral_exp_mul_complex hz, cpow_def, pos.ne', ofReal_log pos.le, mul_comm]

theorem trapezoidTransform_one : trapezoidTransform q 1 = 17 / 16 * (q - 1) := by
  norm_num [trapezoidTransform, windowTransform_eq, hq]
  ring

theorem trapezoidTransform_zero : trapezoidTransform q 0 = Real.log q := by
  have at_zero : windowTransform q 0 = Real.log q := by
    simp [windowTransform, Real.log_nonneg hq.le]
  norm_num [trapezoidTransform, at_zero, windowTransform_eq]
  ring

theorem autocorrelationTransform_one :
    autocorrelationTransform q 1 = 17 / 16 * (q - 1) * Real.log q := by
  rw [autocorrelationTransform, sub_self, trapezoidTransform_one hq, trapezoidTransform_zero hq]

theorem windowTransform_ne_zero (hz : 0 < z.re) : windowTransform q z ≠ 0 := fun zero => by
  have ne : z ≠ 0 := ne_of_apply_ne re hz.ne'
  have power : (q : ℂ) ^ z = 1 := by simpa [windowTransform_eq hq ne, ne, sub_eq_zero] using zero
  exact (Real.one_lt_rpow hq hz).ne' <| by
    rw [← norm_cpow_eq_rpow_re_of_pos (one_pos.trans hq), power, norm_one]

theorem trapezoidTransform_ne_zero (hz : 0 < z.re) : trapezoidTransform q z ≠ 0 :=
  mul_ne_zero (by norm_num) <| mul_ne_zero (windowTransform_ne_zero hq hz)
    (windowTransform_ne_zero (by norm_num) (add_pos one_pos hz))

theorem autocorrelationTransform_ne_zero (hz : z.re ∈ Ioo 0 1) : autocorrelationTransform q z ≠ 0 :=
  mul_ne_zero (trapezoidTransform_ne_zero hq hz.1) (trapezoidTransform_ne_zero hq (by simp [hz.2]))

theorem re_autocorrelationTransform_pos (hz : z.re = 1 / 2) :
    0 < (autocorrelationTransform q z).re := by
  have reflect : 1 - z = conj z := by apply Complex.ext <;> norm_num [hz]
  have conj_eq : trapezoidTransform q (conj z) = conj (trapezoidTransform q z) := by
    simp [trapezoidTransform, windowTransform, ← integral_conj, ← exp_conj, map_ofNat]
  simpa [autocorrelationTransform, reflect, conj_eq, mul_conj] using
    trapezoidTransform_ne_zero hq (z := z) (by simp [hz])

open scoped Convolution

theorem integral_trapezoid (z : ℂ) : letI f (x : ℝ) := trapezoid q x.exp * exp (z * x)
    Integrable f ∧ ∫ x, f x = trapezoidTransform q z := by
  let w (r : ℝ) (z : ℂ) := (Ioc 0 r.log).indicator fun x : ℝ => exp (z * x)
  have integrable (r z) : Integrable (w r z) :=
    (Continuous.integrableOn_Ioc (by fun_prop)).integrable_indicator measurableSet_Ioc
  have value (r z) : ∫ x, w r z x = windowTransform r z := integral_indicator measurableSet_Ioc
  have convolution_eq (x : ℝ) :
      trapezoid q x.exp * exp (z * x) = 8 * (w (9 / 8) (1 + z) ⋆[.mul ℝ ℂ] w q z) x := by
    let S := {l ∈ Ioc 1 (9 / 8) | x.exp ∈ Ioc l (q * l)}
    have mem (t : ℝ) : t.exp ∈ S ↔ t ∈ Ioc 0 (9 / 8 : ℝ).log ∧ x - t ∈ Ioc 0 q.log := by
      simp [S, Real.le_log_iff_exp_le, one_pos.trans hq, Real.exp_sub, div_le_iff₀ t.exp_pos,
        -tsub_le_iff_right]
    have positive : S ⊆ Ioi 0 := fun l hl => one_pos.trans hl.1.1
    have length : volume.real S = ∫ t : ℝ, t.exp • S.indicator 1 t.exp := by
      rw [GeneralLemmas.integral_comp_exp, setIntegral_indicator (by measurability), inter_eq_right.2 positive]
      simp
    have integrand (t : ℝ) : (t.exp • S.indicator 1 t.exp : ℝ) * exp (z * x) =
        w (9 / 8) (1 + z) t * w q z (x - t) := by
      by_cases left : t ∈ Ioc 0 (9 / 8 : ℝ).log <;> by_cases right : x - t ∈ Ioc 0 q.log <;>
        simp [w, mem, left, right, ← exp_add, -mem_Ioc]
      ring_nf
    rw [trapezoid, length, ofReal_mul, mul_assoc, ← integral_complex_ofReal, ← integral_mul_const]
    simp [convolution_def, ← integrand]
  have left := integrable (9 / 8) (1 + z)
  have right := integrable q z
  simp only [convolution_eq, integral_const_mul, integral_convolution _ left right, value]
  exact ⟨(left.integrable_convolution (.mul ℝ ℂ) right).const_mul 8,
    by simp [trapezoidTransform, mul_comm]⟩

theorem integral_trapezoid_div_mul_zpow (hs : 0 < s) (k : ℤ) :
    letI f (μ : ℝ) := trapezoid q (μ / s) * μ ^ (k - 1)
    IntegrableOn f (Ioi 0) ∧ ∫ μ in Ioi 0, f μ = s ^ k * (trapezoidTransform q k).re := by
  let F (x : ℝ) := trapezoid q x.exp * x.exp ^ k
  obtain ⟨integrable, eq⟩ : Integrable (F · : ℝ → ℂ) ∧ ∫ x, (F x : ℂ) = trapezoidTransform q k := by
    simpa [F, exp_int_mul] using integral_trapezoid hq k
  have shift (x : ℝ) : x.exp • (trapezoid q (x.exp / s) * x.exp ^ (k - 1)) =
      s ^ k * F (x - s.log) := by
    simp [F, Real.exp_sub, Real.exp_log hs, zpow_sub₀, div_zpow, field]
  simp only [← GeneralLemmas.integrable_comp_exp, ← GeneralLemmas.integral_comp_exp, shift, integral_const_mul,
    integral_sub_right_eq_self F, ← eq, integral_complex_ofReal, ofReal_re, and_true]
  exact (integrable.re.comp_sub_right s.log).const_mul _

theorem integral_autocorrelation (z : ℂ) :
    letI F (u : ℝ) := autocorrelation q (-u).exp * exp (-(z * u))
    Integrable F ∧ ∫ u, F u = autocorrelationTransform q z := by
  let f (z : ℂ) (x : ℝ) := trapezoid q x.exp * exp (z * x)
  have convolution_eq (u : ℝ) : autocorrelation q (-u).exp * exp (-(z * u)) =
      (f (1 - z) ⋆[.mul ℝ ℂ] fun x => f z (-x)) u := by
    rw [autocorrelation, ← GeneralLemmas.integral_comp_exp, ← integral_complex_ofReal, ← integral_mul_const]
    congr with x
    simp [f, Real.exp_sub, Real.exp_neg, inv_mul_eq_div, mul_sub, sub_mul, exp_sub, exp_neg, field]
  obtain ⟨left, left_eq⟩ : Integrable (f z) ∧ ∫ x, f z x = _ := integral_trapezoid hq z
  obtain ⟨right, right_eq⟩ : Integrable (f (1 - z)) ∧ ∫ x, f (1 - z) x = _ :=
    integral_trapezoid hq (1 - z)
  simp only [convolution_eq, integral_convolution _ right left.comp_neg]
  exact ⟨right.integrable_convolution _ left.comp_neg,
    by simp [integral_neg_eq_self (f z), left_eq, right_eq, autocorrelationTransform, mul_comm]⟩

end Mellin
