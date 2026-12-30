import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps

open Filter Complex MeasureTheory Set
open scoped Real Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Bessel

lemma le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have := sum_le_hasSum (Finset.range 2) (fun n _ => by rw [pow_mul]; positivity) (Real.hasSum_cosh u)
  simpa [Finset.sum_range_succ, Nat.factorial] using this

lemma int_inv_cosh : Integrable fun u : ℝ => (Real.cosh u)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (Real.continuous_cosh.inv₀ fun u => (Real.cosh_pos u).ne').aestronglyMeasurable (.of_forall fun u => ?_)
  have := le_cosh u
  have := Real.cosh_pos u
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ this (by positivity)]
  nlinarith

lemma integrable_exp_neg_cosh_mul_cosh_pow {h : ℝ} (hh : 0 < h) (j : ℕ) : Integrable fun u : ℝ => Real.exp (-h * Real.cosh u) * Real.cosh u ^ j := by
  refine (int_inv_cosh.const_mul ((j + 1).factorial / h ^ (j + 1))).mono' (by fun_prop) (.of_forall fun u => ?_)
  have c := Real.cosh_pos u
  have := Real.pow_div_factorial_le_exp (h * Real.cosh u) (by positivity) (j + 1)
  have f : (0 : ℝ) < (j + 1).factorial := by positivity
  rw [Real.norm_of_nonneg (by positivity), neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (by positivity))
  field_simp; ring

variable (t : ℝ) (j : ℕ) {w : ℂ}
def E (w : ℂ) (u : ℝ) : ℂ := exp (-2 * π * w * Real.cosh u)
def K (w : ℂ) : ℂ := ∫ u : ℝ, E w u * (Real.cosh u ^ j * Real.cos (t * u) : ℝ)

lemma norm_E (w : ℂ) (u : ℝ) : ‖E w u‖ = Real.exp (-(2 * π * w.re) * Real.cosh u) := by
  rw [E, norm_exp]; simp [-ofReal_cosh]
lemma cont_E (w : ℂ) : Continuous (E w) := by unfold E; fun_prop

lemma norm_le (w : ℂ) {g : ℝ} {u : ℝ} (hg : |g| ≤ Real.cosh u ^ j) (h : ℝ) (hw : h ≤ w.re) :
    ‖E w u * g‖ ≤ Real.exp (-(2 * π) * (w.re - h)) * (Real.exp (-(2 * π * h) * Real.cosh u) * Real.cosh u ^ j) := by
  rw [norm_mul, norm_E, norm_real, ← mul_assoc, ← Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) hg (norm_nonneg _) (Real.exp_pos _).le
  have := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hw)) (sub_nonneg.2 (Real.one_le_cosh u))
  nlinarith

lemma int_E (hw : 0 < w.re) {g : ℝ → ℝ} (c : Continuous g) (hg : ∀ u, |g u| ≤ Real.cosh u ^ j) : Integrable fun u => E w u * g u := by
  have := cont_E w
  exact ((integrable_exp_neg_cosh_mul_cosh_pow (h := 2 * π * w.re) (by positivity) j).const_mul _).mono' (by fun_prop) (.of_forall fun u => norm_le j w (hg u) _ le_rfl)

lemma abs_cc (u : ℝ) : |Real.cosh u ^ j * Real.cos (t * u)| ≤ Real.cosh u ^ j := by
  have := Real.cosh_pos u
  rw [abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

lemma int_K (hw : 0 < w.re) : Integrable fun u : ℝ => E w u * (Real.cosh u ^ j * Real.cos (t * u) : ℝ) :=
  int_E j hw (by fun_prop) (abs_cc t j)

lemma K_le {h : ℝ} (hh : 0 < h) : ∃ C, ∀ w : ℂ, h ≤ w.re → ‖K t j w‖ ≤ C * Real.exp (-(2 * π) * w.re) := by
  refine ⟨Real.exp (2 * π * h) * ∫ u, Real.exp (-(2 * π * h) * Real.cosh u) * Real.cosh u ^ j, fun w hw => ?_⟩
  refine (norm_integral_le_of_norm_le ((integrable_exp_neg_cosh_mul_cosh_pow (h := 2 * π * h) (by positivity) j).const_mul _) (.of_forall fun u => norm_le j w (abs_cc t j u) h hw)).trans_eq ?_
  rw [integral_const_mul, mul_right_comm (Real.exp _), ← Real.exp_add]; congr 2; ring

lemma K_deriv (hw : 0 < w.re) : HasDerivAt (K t j) (-2 * π * K t (j + 1) w) w := by
  have o : {z : ℂ | w.re / 2 < z.re} ∈ 𝓝 w := (isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hw)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun z u => E z u * (Real.cosh u ^ j * Real.cos (t * u) : ℝ))
    (F' := fun z u => -2 * π * (E z u * (Real.cosh u ^ (j + 1) * Real.cos (t * u) : ℝ))) o
    (.of_forall fun z => by have := cont_E z; fun_prop) (int_K t j hw) ((int_K t (j + 1) hw).const_mul _).1
    (.of_forall fun u z hz => ?_) ((integrable_exp_neg_cosh_mul_cosh_pow (h := 2 * π * (w.re / 2)) (by positivity) (j + 1)).const_mul ‖(-2 * π : ℂ)‖) (.of_forall fun u z _ => ?_)).2
  · rwa [integral_const_mul] at this
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_le (j + 1) z (abs_cc t _ u) _ hz.le).trans ?_) (norm_nonneg _)
    have := Real.cosh_pos u
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := mul_pos Real.pi_pos (sub_pos.2 hz)
    nlinarith
  · have := ((((hasDerivAt_id z).const_mul (-2 * π : ℂ)).mul_const (Real.cosh u : ℂ)).cexp).mul_const ((Real.cosh u ^ j * Real.cos (t * u) : ℝ) : ℂ)
    refine this.congr_deriv ?_
    simp only [E, id, ofReal_mul, ofReal_pow]; ring

lemma K_eqn (hw : 0 < w.re) : (2 * π * w) ^ 2 * K t 2 w - 2 * π * w * K t 1 w - ((2 * π * w) ^ 2 - t ^ 2) * K t 0 w = 0 := by
  have i2 := (int_K t 2 hw).const_mul ((2 * π * w) ^ 2)
  have i1 := (int_K t 1 hw).const_mul (2 * π * w)
  have i0 := (int_K t 0 hw).const_mul ((2 * π * w) ^ 2 - t ^ 2)
  simp only [K, ← integral_const_mul]
  rw [← integral_sub i2 i1, ← integral_sub (by exact i2.sub i1) i0]
  have a : Integrable fun u => E w u * (Real.sinh u * Real.cos (t * u) : ℝ) := int_E 1 hw (by fun_prop) fun u => by
    rw [abs_mul, pow_one, Real.abs_sinh, ← Real.cosh_abs]
    exact (mul_le_of_le_one_right (Real.sinh_nonneg_iff.2 (abs_nonneg u)) (Real.abs_cos_le_one _)).trans (Real.sinh_lt_cosh _).le
  have b : Integrable fun u => E w u * (Real.sin (t * u) : ℝ) := int_E 0 hw (by fun_prop) fun u => by simpa using Real.abs_sin_le_one _
  refine integral_eq_zero_of_hasDerivAt_of_integrable (fun u => ?_) ((i2.sub i1).sub i0) ((a.const_mul (-2 * π * w)).add (b.const_mul t))
  have e : HasDerivAt (E w) (E w u * (-2 * π * w * Real.sinh u)) u := ((Real.hasDerivAt_cosh u).ofReal_comp.const_mul _).cexp
  have l := (hasDerivAt_id u).const_mul t
  refine (((e.mul ((Real.hasDerivAt_sinh u).mul l.cos).ofReal_comp).const_mul (-2 * π * w)).add ((e.mul l.sin.ofReal_comp).const_mul (t : ℂ))).congr_deriv ?_
  have : (Real.cosh u : ℂ) ^ 2 = Real.sinh u ^ 2 + 1 := by exact_mod_cast Real.cosh_sq u
  simp only [id, Pi.mul_apply, ofReal_mul, ofReal_pow, ofReal_add, ofReal_neg, ofReal_one, this]; ring

lemma W_eq (y : ℝ) : ((ArchimedeanType.maass t).W y : ℂ) = √y * K t 0 y := by
  simp only [ArchimedeanType.W, K, E, ofReal_mul, ← integral_complex_ofReal, ofReal_exp, pow_zero, one_mul, ofReal_neg, ofReal_ofNat]

lemma K_real {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y : ℝ => K t j y) (-2 * π * K t (j + 1) y) y :=
  (K_deriv t j (w := y) hy).comp_ofReal

lemma sqrt_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y : ℝ => (√y : ℂ)) (√y / (2 * y)) y := by
  convert (Real.hasDerivAt_sqrt hy.ne').ofReal_comp using 1
  have := Real.sqrt_pos.2 hy
  norm_cast; field_simp; exact Real.sq_sqrt hy.le

lemma whittaker : Maass.Automorphic.Series.Whittaker (1 / 4 + (t : ℂ) ^ 2) 1 ((ArchimedeanType.maass t).W ·) := by
  simp only [W_eq]
  refine ⟨fun y => √y / (2 * y) * K t 0 y + √y * (-2 * π * K t 1 y), fun y hy => ⟨(sqrt_deriv hy).mul (K_real t 0 hy), ?_⟩⟩
  have y0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  refine ((((sqrt_deriv hy).div ((hasDerivAt_id y).ofReal_comp.const_mul 2) (by simpa using hy.ne')).mul (K_real t 0 hy)).add
    ((sqrt_deriv hy).mul ((K_real t 1 hy).const_mul (-2 * π : ℂ)))).congr_deriv ?_
  have := K_eqn t (w := y) hy
  simp only [id, Pi.div_apply, zero_add, Nat.reduceAdd, ofReal_one, Int.cast_one]
  field_simp
  linear_combination (16 * √y : ℂ) * this

lemma W_le {y : ℝ} (hy : 0 < y) : |(ArchimedeanType.maass t).W y| ≤ Real.exp (-y) := by
  have i := (integrable_exp_neg_mul_sq (b := π * y) (by positivity)).const_mul (Real.exp (-y))
  have := norm_integral_le_of_norm_le (f := fun u => Real.exp (-2 * π * y * Real.cosh u) * Real.cos (t * u)) i (.of_forall fun u => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (le_cosh u) (mul_pos Real.pi_pos hy).le
    have := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hy.le
    nlinarith)
  rw [integral_const_mul, integral_gaussian, div_mul_cancel_left₀ Real.pi_ne_zero, Real.sqrt_inv] at this
  have s := Real.sqrt_pos.2 hy
  rw [ArchimedeanType.W, abs_mul, abs_of_pos s]
  refine (mul_le_mul_of_nonneg_left this s.le).trans_eq (by field_simp)

end GeneralLinearForms.ClassicalNewforms.Bessel
