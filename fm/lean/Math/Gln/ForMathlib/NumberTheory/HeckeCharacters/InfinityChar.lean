import Mathlib.NumberTheory.NumberField.Norm
import Gln.ForMathlib.NumberTheory.HeckeCharacters.Proof.Defs

open scoped NumberField
open NumberField Complex

namespace Science.HeckeCharacters

variable {K : Type*} [Field K]

theorem isTotallyPositive_one : IsTotallyPositive (1 : K) := fun σ => by simp

theorem IsTotallyPositive.mul {x y : K} (hx : IsTotallyPositive x) (hy : IsTotallyPositive y) :
    IsTotallyPositive (x * y) := fun σ => by
  rw [map_mul]; exact mul_pos (hx σ) (hy σ)

theorem IsTotallyPositive.inv {x : K} (hx : IsTotallyPositive x) : IsTotallyPositive x⁻¹ :=
  fun σ => by rw [map_inv₀]; exact inv_pos.2 (hx σ)

theorem IsTotallyPositive.div {x y : K} (hx : IsTotallyPositive x) (hy : IsTotallyPositive y) :
    IsTotallyPositive (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

theorem isTotallyPositive_mul_self {x : K} (hx : x ≠ 0) : IsTotallyPositive (x * x) := fun σ => by
  rw [map_mul]; exact mul_self_pos.2 ((map_ne_zero σ).2 hx)

theorem isTotallyPositive_sq {x : K} (hx : x ≠ 0) : IsTotallyPositive (x ^ 2) := by
  rw [sq]; exact isTotallyPositive_mul_self hx

variable [NumberField K]

theorem infinityChar_eq_exp (τ : InfinityType K) {x : K} (hx : x ≠ 0) :
    infinityChar τ x = exp (phase τ x * I) := by
  classical
  have hw (w : InfinitePlace K) : 0 < w x := InfinitePlace.pos_iff.2 hx
  unfold infinityChar phase
  push_cast
  rw [add_mul, exp_add, Finset.sum_mul, Finset.sum_mul, exp_sum, exp_sum]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    have h := norm_mul_exp_arg_mul_I (w.1.embedding x)
    rw [InfinitePlace.norm_embedding_eq] at h
    have h0 : ((w.1 x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hw w.1).ne'
    rw [show w.1.embedding x / (w.1 x : ℝ) = exp (arg (w.1.embedding x) * I) by
      rw [div_eq_iff h0, mul_comm, h], ← exp_int_mul, mul_assoc]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (hw w).ne'), ← ofReal_log (hw w).le]
    congr 1
    ring

@[simp] theorem infinityChar_zero (x : K) : infinityChar (0 : InfinityType K) x = 1 := by
  simp [infinityChar]

theorem norm_infinityChar (τ : InfinityType K) {x : K} (hx : x ≠ 0) :
    ‖infinityChar τ x‖ = 1 := by
  rw [infinityChar_eq_exp τ hx, norm_exp_ofReal_mul_I]

theorem infinityChar_ne_zero (τ : InfinityType K) {x : K} (hx : x ≠ 0) :
    infinityChar τ x ≠ 0 := by
  rw [infinityChar_eq_exp τ hx]; exact exp_ne_zero _

@[simp] theorem infinityChar_one (τ : InfinityType K) : infinityChar τ (1 : K) = 1 := by
  simp [infinityChar]

theorem infinityChar_mul (τ : InfinityType K) (x y : K) :
    infinityChar τ (x * y) = infinityChar τ x * infinityChar τ y := by
  classical
  unfold infinityChar
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [← mul_zpow, map_mul, map_mul, ofReal_mul, mul_div_mul_comm]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_mul, ofReal_mul, mul_cpow_ofReal_nonneg (apply_nonneg _ _) (apply_nonneg _ _)]

theorem infinityChar_inv (τ : InfinityType K) {x : K} (hx : x ≠ 0) :
    infinityChar τ x⁻¹ = (infinityChar τ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← infinityChar_mul, inv_mul_cancel₀ hx, infinityChar_one]

theorem infinityChar_div (τ : InfinityType K) (x : K) {y : K} (hy : y ≠ 0) :
    infinityChar τ (x / y) = infinityChar τ x / infinityChar τ y := by
  rw [div_eq_mul_inv, infinityChar_mul, infinityChar_inv τ hy, div_eq_mul_inv]

theorem infinityChar_pow (τ : InfinityType K) (x : K) (n : ℕ) :
    infinityChar τ (x ^ n) = infinityChar τ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, infinityChar_mul, ih, pow_succ]

theorem phase_add (σ τ : InfinityType K) (x : K) : phase (σ + τ) x = phase σ x + phase τ x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem phase_zsmul (m : ℤ) (τ : InfinityType K) (x : K) : phase (m • τ) x = m * phase τ x := by
  simp only [phase, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_id, mul_add, Finset.mul_sum, mul_assoc]

theorem infinityChar_add (σ τ : InfinityType K) {x : K} (hx : x ≠ 0) :
    infinityChar (σ + τ) x = infinityChar σ x * infinityChar τ x := by
  simp only [infinityChar_eq_exp _ hx, phase_add, ofReal_add, add_mul, exp_add]

theorem infinityChar_zsmul (m : ℤ) (τ : InfinityType K) {x : K} (hx : x ≠ 0) :
    infinityChar (m • τ) x = infinityChar τ x ^ m := by
  simp only [infinityChar_eq_exp _ hx, phase_zsmul, ← exp_int_mul]
  push_cast
  rw [mul_assoc]

theorem infinityChar_neg (τ : InfinityType K) {x : K} (hx : x ≠ 0) :
    infinityChar (-τ) x = (infinityChar τ x)⁻¹ := by
  rw [← neg_one_zsmul, infinityChar_zsmul _ _ hx, zpow_neg_one]

theorem infinityChar_sum {ι : Type*} (s : Finset ι) (τ : ι → InfinityType K) {x : K}
    (hx : x ≠ 0) : infinityChar (∑ j ∈ s, τ j) x = ∏ j ∈ s, infinityChar (τ j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, infinityChar_add _ _ hx, ih]

theorem sum_mult_mul_log {x : K} (hx : x ≠ 0) :
    ∑ w : InfinitePlace K, w.mult * Real.log (w x) = Real.log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne']
  simp only [Real.log_pow]

theorem phase_normType (s : ℝ) (x : K) :
    phase (normType K s) x = s * ∑ w : InfinitePlace K, w.mult * Real.log (w x) := by
  simp [phase, normType, Finset.mul_sum, mul_assoc]

theorem infinityChar_normType (s : ℝ) {x : K} (hx : x ≠ 0) :
    infinityChar (normType K s) x = ((|(Algebra.norm ℚ x : ℝ)| : ℝ) : ℂ) ^ (I * s) := by
  have h : 0 < |(Algebra.norm ℚ x : ℝ)| :=
    abs_pos.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hx))
  rw [infinityChar_eq_exp _ hx, phase_normType, sum_mult_mul_log hx,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 h.ne'), ← ofReal_log h.le]
  congr 1
  push_cast
  ring

theorem absNorm_span_eq (α : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {α}) : ℝ) = |(Algebra.norm ℚ (α : K) : ℝ)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int]
  push_cast
  rfl

theorem infinityChar_normType_coe (s : ℝ) {α : 𝓞 K} (hα : α ≠ 0) :
    infinityChar (normType K s) (α : K) = (Ideal.absNorm (Ideal.span {α}) : ℂ) ^ (I * s) := by
  rw [infinityChar_normType s (RingOfIntegers.coe_ne_zero_iff.2 hα), ← absNorm_span_eq,
    ofReal_natCast]

end Science.HeckeCharacters
