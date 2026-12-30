import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open Complex MeasureTheory Filter
open scoped Nat Real ComplexConjugate

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {g s : X → ℂ}

theorem norm_mul_pow_mul_cexp_le (k : ℕ) (α : ℂ) (R : ℝ) (h : ‖α‖ ≤ R) (a b : ℂ) :
    ‖a * b ^ k * cexp (α * b)‖ ≤ (k ! : ℝ) * (‖a‖ * Real.exp ((R + 1) * ‖b‖)) := by
  have h1 := Real.pow_div_factorial_le_exp ‖b‖ (norm_nonneg _) k
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : ‖cexp (α * b)‖ ≤ Real.exp (R * ‖b‖) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
    rw [norm_mul]; gcongr
  rw [norm_mul, norm_mul, norm_pow, add_mul, one_mul, Real.exp_add]
  calc ‖a‖ * ‖b‖ ^ k * ‖cexp (α * b)‖ ≤ ‖a‖ * (Real.exp ‖b‖ * k !) * Real.exp (R * ‖b‖) := by gcongr
    _ = _ := by ring

theorem hasDerivAt_integral_mul_pow_mul_cexp (hg : Measurable g) (hs : Measurable s)
    (h : ∀ R : ℝ, Integrable (fun x => ‖g x‖ * Real.exp (R * ‖s x‖)) μ) (k : ℕ) (α : ℂ) :
    HasDerivAt (fun a : ℂ => ∫ x, g x * s x ^ k * cexp (a * s x) ∂μ)
      (∫ x, g x * s x ^ (k + 1) * cexp (α * s x) ∂μ) α := by
  have hm : ∀ (k : ℕ) (a : ℂ), AEStronglyMeasurable (fun x => g x * s x ^ k * cexp (a * s x)) μ :=
    fun k a => (by fun_prop : Measurable fun x => g x * s x ^ k * cexp (a * s x)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun a x => g x * s x ^ k * cexp (a * s x))
    (F' := fun a x => g x * s x ^ (k + 1) * cexp (a * s x)) (Metric.ball_mem_nhds α one_pos)
    (Eventually.of_forall (hm k)) ?_ (hm _ _)
    (bound := fun x => ((k + 1)! : ℝ) * (‖g x‖ * Real.exp ((‖α‖ + 1 + 1) * ‖s x‖)))
    (Eventually.of_forall fun x a ha => ?_) ((h _).const_mul _)
    (Eventually.of_forall fun x a _ => ?_)).2
  · exact ((h (‖α‖ + 1)).const_mul (k ! : ℝ)).mono' (hm _ _)
      (Eventually.of_forall fun x => norm_mul_pow_mul_cexp_le k α _ le_rfl _ _)
  · refine norm_mul_pow_mul_cexp_le _ _ _ ?_ _ _
    have := norm_le_norm_add_norm_sub' a α
    rw [mem_ball_iff_norm] at ha
    linarith
  · have := (((hasDerivAt_id a).mul_const (s x)).cexp).const_mul (g x * s x ^ k)
    simp only [id, one_mul] at this
    exact this.congr_deriv (by ring)

theorem integral_mul_pow_mul_cexp_eq (hg : Measurable g) (hs : Measurable s)
    (h : ∀ R : ℝ, Integrable (fun x => ‖g x‖ * Real.exp (R * ‖s x‖)) μ) (A B : ℂ)
    (h0 : ∀ a : ℂ, ∫ x, g x * cexp (a * s x) ∂μ = A * cexp (a * B)) (k : ℕ) (α : ℂ) :
    ∫ x, g x * s x ^ k * cexp (α * s x) ∂μ = A * B ^ k * cexp (α * B) := by
  induction k generalizing α with
  | zero => simpa using h0 α
  | succ k ih =>
    have h1 := hasDerivAt_integral_mul_pow_mul_cexp hg hs h k α
    rw [funext ih] at h1
    have h2 := (((hasDerivAt_id α).mul_const B).cexp).const_mul (A * B ^ k)
    simp only [id, one_mul] at h2
    rw [h1.unique h2]; ring

theorem integrable_exp_neg_mul_sq_norm_add_mul_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {a : ℝ} (ha : 0 < a) (R : ℝ) :
    Integrable fun v : V => Real.exp (-a * ‖v‖ ^ 2 + R * ‖v‖) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := ((a / 2 : ℝ) : ℂ))
    (by simpa using ha) 0 0).norm.const_mul (Real.exp (R ^ 2 / (2 * a)))
  refine h.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : (-((a / 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : V) v : ℝ) : ℂ)).re = -(a / 2) * ‖v‖ ^ 2 := by
    rw [zero_mul, add_zero]; norm_cast
  rw [e]
  have : 0 ≤ (a * ‖v‖ - R) ^ 2 / (2 * a) := by positivity
  have e2 : (a * ‖v‖ - R) ^ 2 / (2 * a) = R ^ 2 / (2 * a) + a / 2 * ‖v‖ ^ 2 - R * ‖v‖ := by
    field_simp; ring
  linarith

theorem integral_gaussian_mul_cexp {a : ℝ} (ha : 0 < a) (α : ℂ) :
    ∫ x : ℝ, cexp (-a * x ^ 2) * cexp (α * x) = (√(π / a) : ℝ) * cexp (α ^ 2 / (4 * a)) := by
  have h := integral_cexp_quadratic (b := -(a : ℂ)) (by simpa using ha) α 0
  simp only [add_zero, neg_neg, zero_sub] at h
  simp_rw [← Complex.exp_add]
  rw [h, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  push_cast
  congr 2
  ring

theorem integral_gaussian_mul_self_mul_cexp {a : ℝ} (ha : 0 < a) (α : ℂ) :
    ∫ x : ℝ, cexp (-a * x ^ 2) * x * cexp (α * x) =
      (√(π / a) : ℝ) * (α / (2 * a)) * cexp (α ^ 2 / (4 * a)) := by
  have h1 := hasDerivAt_integral_mul_pow_mul_cexp (μ := volume) (g := fun x : ℝ => cexp (-a * x ^ 2)) (s := fun x : ℝ => (x : ℂ))
    (by fun_prop) (by fun_prop) (fun R => (integrable_exp_neg_mul_sq_norm_add_mul_norm (V := ℝ) ha R).congr (Eventually.of_forall fun x => by
      simp only [Complex.norm_exp, Real.exp_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      congr 2; norm_cast)) 0 α
  simp only [pow_zero, mul_one, zero_add, pow_one] at h1
  rw [funext (integral_gaussian_mul_cexp ha)] at h1
  have h2 := ((((hasDerivAt_id α).pow 2).div_const (4 * (a : ℂ))).cexp).const_mul ((√(π / a) : ℝ) : ℂ)
  have h3 := h1.unique h2
  rw [h3]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [Pi.pow_apply, id]
  field_simp
  norm_num
  ring

theorem integral_complexGaussian {a : ℝ} (ha : 0 < a) (α β : ℂ) :
    ∫ z : ℂ, cexp (-a * ‖z‖ ^ 2 + α * z + β * conj z) = π / a * cexp (α * β / a) := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm).integral_comp'
    (fun z : ℂ => cexp (-a * ‖z‖ ^ 2 + α * z + β * conj z))
  rw [← h]
  have e : ∀ p : ℝ × ℝ, cexp (-a * ‖Complex.measurableEquivRealProd.symm p‖ ^ 2
      + α * Complex.measurableEquivRealProd.symm p + β * conj (Complex.measurableEquivRealProd.symm p)) =
      (cexp (-a * p.1 ^ 2) * cexp ((α + β) * p.1)) * (cexp (-a * p.2 ^ 2) * cexp ((I * (α - β)) * p.2)) := by
    intro p
    have e1 : Complex.measurableEquivRealProd.symm p = p.1 + p.2 * I := by
      apply Complex.ext <;> simp
    have e2 : ((‖(p.1 + p.2 * I : ℂ)‖ : ℝ) : ℂ) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [← ofReal_pow, Complex.sq_norm, normSq_add_mul_I]; push_cast; rfl
    rw [e1, e2]
    simp only [← Complex.exp_add, map_add, map_mul, conj_ofReal, conj_I]
    congr 1; ring
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : ℝ => cexp (-a * x ^ 2) * cexp ((α + β) * x))
    (fun x : ℝ => cexp (-a * x ^ 2) * cexp ((I * (α - β)) * x)), integral_gaussian_mul_cexp ha, integral_gaussian_mul_cexp ha,
    mul_mul_mul_comm, ← Complex.exp_add, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  congr 2
  rw [mul_pow, I_sq]
  field_simp
  ring

theorem integrable_norm_complexGaussian_mul_exp {a : ℝ} (ha : 0 < a) (β : ℂ) (t : ℂ → ℂ) (ht : Measurable t) (hn : ∀ z, ‖t z‖ = ‖z‖) (R : ℝ) :
    Integrable fun z : ℂ => ‖cexp (-a * ‖z‖ ^ 2 + β * t z)‖ * Real.exp (R * ‖z‖) := by
  refine (integrable_exp_neg_mul_sq_norm_add_mul_norm (V := ℂ) ha (‖β‖ + R)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity), Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := re_le_norm (β * t z)
  rw [norm_mul, hn] at h1
  have e : (-(a : ℂ) * (‖z‖ : ℂ) ^ 2).re = -a * ‖z‖ ^ 2 := by norm_cast
  rw [add_re, e]; linarith

theorem integral_pow_mul_complexGaussian {a : ℝ} (ha : 0 < a) (α β : ℂ) (k : ℕ) :
    ∫ z : ℂ, z ^ k * cexp (-a * ‖z‖ ^ 2 + α * z + β * conj z) = π / a * (β / a) ^ k * cexp (α * β / a) := by
  have h := integral_mul_pow_mul_cexp_eq (μ := volume) (g := fun z : ℂ => cexp (-a * ‖z‖ ^ 2 + β * conj z)) (s := fun z => z)
    (by fun_prop) (by fun_prop) (integrable_norm_complexGaussian_mul_exp ha β _ (by fun_prop) (by simp)) (π / a) (β / a)
    (fun α => by
      rw [← mul_div_assoc, ← integral_complexGaussian ha α β]
      congr 1; funext z; rw [← Complex.exp_add]; congr 1; ring) k α
  rw [mul_div_assoc α, ← h]
  congr 1; funext z
  rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2; ring

theorem integral_conj_pow_mul_complexGaussian {a : ℝ} (ha : 0 < a) (α β : ℂ) (k : ℕ) :
    ∫ z : ℂ, conj z ^ k * cexp (-a * ‖z‖ ^ 2 + α * z + β * conj z) = π / a * (α / a) ^ k * cexp (α * β / a) := by
  have h := integral_mul_pow_mul_cexp_eq (μ := volume) (g := fun z : ℂ => cexp (-a * ‖z‖ ^ 2 + α * z)) (s := fun z => conj z)
    (by fun_prop) (by fun_prop) (fun R => by simpa using integrable_norm_complexGaussian_mul_exp ha α (fun z => z) (by fun_prop) (by simp) R)
    (π / a) (α / a)
    (fun β => by
      rw [← mul_div_assoc, mul_comm β, ← integral_complexGaussian ha α β]
      congr 1; funext z; rw [← Complex.exp_add]) k β
  rw [mul_comm α, mul_div_assoc β, ← h]
  congr 1; funext z
  rw [mul_right_comm, ← Complex.exp_add, mul_comm]

end AnalyticNumberTheory
