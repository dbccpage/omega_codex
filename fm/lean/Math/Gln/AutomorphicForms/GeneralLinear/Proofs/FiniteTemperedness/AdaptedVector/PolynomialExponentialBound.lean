import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open Filter Complex Polynomial MeasureTheory
open scoped Classical Topology ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_good
open GeneralLinearForms.AdaptedFunctions

def sh : Module.End ℂ (ℤ → ℂ) := LinearMap.funLeft ℂ ℂ fun j => j - 1

theorem sh_pow (i : ℕ) (c : ℤ → ℂ) (j : ℤ) : (sh ^ i) c j = c (j - i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => rw [pow_succ', Module.End.mul_apply]; show (sh ^ i) c (j - 1) = _; rw [ih]; congr 1; push_cast; ring

theorem sh_ev (Q : ℂ[X]) (c : ℤ → ℂ) (j : ℤ) : aeval sh Q c j = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * c (j - i) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  simp [sh_pow]

theorem ev0_zero (r : ℝ) : EventuallyRecurrentNoZeroInDisc r 0 := ⟨1, 0, by simp, by simp⟩

theorem ev0_add {r : ℝ} {c c' : ℤ → ℂ} (z : ℂ) (h : EventuallyRecurrentNoZeroInDisc r c) (h' : EventuallyRecurrentNoZeroInDisc r c') : EventuallyRecurrentNoZeroInDisc r (fun j => c j * z + c' j) := by
  obtain ⟨Q, a, h1, h2⟩ := h
  obtain ⟨Q', a', h1', h2'⟩ := h'
  refine ⟨Q * Q', max a a' + (Q.natDegree + Q'.natDegree : ℕ), fun x hx => by rw [eval_mul]; exact mul_ne_zero (h1 x hx) (h1' x hx), fun j hj => ?_⟩
  have e : (fun j => c j * z + c' j) = z • c + c' := by funext j; simp [mul_comm]
  have e1 : aeval sh (Q * Q') c j = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_apply, sh_ev]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [sh_ev, h2 _ (by have := le_max_left a a'; push_cast at hj; omega), mul_zero]
  have e2 : aeval sh (Q * Q') c' j = 0 := by
    rw [map_mul, Module.End.mul_apply, sh_ev]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [sh_ev, h2' _ (by have := le_max_right a a'; push_cast at hj; omega), mul_zero]
  rw [← sh_ev (Q * Q') (fun j => c j * z + c' j), e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, e1, e2]; simp

theorem ev0_sum {r : ℝ} {ι : Type} (s : Finset ι) (c : ι → ℤ → ℂ) (z : ι → ℂ) (h : ∀ i, EventuallyRecurrentNoZeroInDisc r (c i)) : EventuallyRecurrentNoZeroInDisc r fun j => ∑ i ∈ s, c i j * z i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ev0_zero r
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact ev0_add _ (h a) ih

theorem integrable_norm_sq_of_compactSupport {d : ℝ → ℂ} (h : IsContinuousCompactSupport₅ d) : Integrable fun x => ‖d x‖ ^ 2 := by
  have c : Continuous fun x => ‖d x‖ ^ 2 := h.1.norm.pow 2
  exact c.integrable_of_hasCompactSupport (h.2.comp_left (g := fun t : ℂ => ‖t‖ ^ 2) (by simp))

theorem lintegral_enorm_sq_mul_const {X : Type} [MeasurableSpace X] {μ : Measure X} {d : X → ℂ} (h : Integrable (fun x => ‖d x‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ‖d x‖ₑ ^ 2 * ENNReal.ofReal c ∂μ = ENNReal.ofReal ((∫ x, ‖d x‖ ^ 2 ∂μ) * c) := by
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul' hc, ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun x => by positivity)]
  congr 2; funext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem cs {d e : ℝ → ℂ} (h : IsContinuousCompactSupport₅ d) (h' : IsContinuousCompactSupport₅ e) (a : ℝ) : ‖∫ x, d x * conj (e (x + a))‖ ^ 2 ≤ (∫ x, ‖d x‖ ^ 2) * ∫ x, ‖e x‖ ^ 2 := by
  have c2 : Continuous fun x => e (x + a) := h'.1.comp (continuous_id.add continuous_const)
  have k2 : HasCompactSupport fun x => e (x + a) := h'.2.comp_homeomorph (Homeomorph.addRight a)
  have H := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two (h.1.memLp_of_hasCompactSupport h.2) (c2.memLp_of_hasCompactSupport k2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at H
  rw [integral_add_right_eq_self (fun x => ‖e x‖ ^ 2) a] at H
  have h1 : ‖∫ x, d x * conj (e (x + a))‖ ≤ ∫ x, ‖d x‖ * ‖e (x + a)‖ := (norm_integral_le_integral_norm _).trans (le_of_eq (by simp))
  have p1 : 0 ≤ ∫ x, ‖d x‖ ^ 2 := integral_nonneg fun x => by positivity
  have p2 : 0 ≤ ∫ x, ‖e x‖ ^ 2 := integral_nonneg fun x => by positivity
  calc _ ≤ (√(∫ x, ‖d x‖ ^ 2) * √(∫ x, ‖e x‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans H) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt p1, Real.sq_sqrt p2]

theorem dens {D : ℕ} {d₀ : ℝ → ℂ} {d : Fin D → ℝ → ℂ} (h₀ : IsContinuousCompactSupport₅ d₀) (h : ∀ i, IsContinuousCompactSupport₅ (d i)) (s₀ : ℝ) (s : Fin D → ℝ) {Q C : ℝ} (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (H : ∀ ρ : ℝ → ℂ, Continuous ρ → ‖∫ x, d₀ x * ρ (x + s₀)‖ ^ 2 * Q ≤ C * ∑ i, ‖∫ x, d i x * ρ (x + s i)‖ ^ 2) :
    ∫⁻ x, ‖d₀ x‖ₑ ^ 2 * ENNReal.ofReal Q ≤ ∑ i, ∫⁻ x, ‖d i x‖ₑ ^ 2 * ENNReal.ofReal C := by
  have p : ∀ e : ℝ → ℂ, 0 ≤ ∫ x, ‖e x‖ ^ 2 := fun e => integral_nonneg fun x => by positivity
  rw [lintegral_enorm_sq_mul_const (integrable_norm_sq_of_compactSupport h₀) hQ, Finset.sum_congr rfl fun i _ => lintegral_enorm_sq_mul_const (integrable_norm_sq_of_compactSupport (h i)) hC, ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (p _) hC]
  refine ENNReal.ofReal_le_ofReal ?_
  have H1 := H (fun x => conj (d₀ (x - s₀))) (continuous_conj.comp (h₀.1.comp (continuous_id.sub continuous_const)))
  have e0 : ‖∫ x, d₀ x * conj (d₀ (x + s₀ - s₀))‖ = ∫ x, ‖d₀ x‖ ^ 2 := by
    simp only [add_sub_cancel_right, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (p _)]
  beta_reduce at H1
  rw [e0] at H1
  have H2 : ∑ i, ‖∫ x, d i x * conj (d₀ (x + s i - s₀))‖ ^ 2 ≤ (∑ i, ∫ x, ‖d i x‖ ^ 2) * ∫ x, ‖d₀ x‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [add_sub_assoc]
    exact cs (h i) h₀ _
  rw [← Finset.sum_mul]
  have pS : 0 ≤ ∑ i, ∫ x, ‖d i x‖ ^ 2 := Finset.sum_nonneg fun i _ => p _
  rcases (p d₀).eq_or_lt with e | e
  · rw [← e, zero_mul]; positivity
  · refine le_of_mul_le_mul_right ?_ e
    nlinarith [mul_le_mul_of_nonneg_left H2 hC]

theorem exists_polynomial_le_const_mul_exponential (N : ℕ) {r : ℝ} (hr : 1 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ((j : ℝ) + 1) ^ N ≤ C * r ^ j := by
  obtain ⟨B, hB⟩ := (tendsto_pow_const_div_const_pow_of_one_lt N hr).bddAbove_range
  have r0 : 0 < r := by linarith
  refine ⟨|B| * r, by positivity, fun j => ?_⟩
  have := (hB ⟨j + 1, rfl⟩).trans (le_abs_self B)
  beta_reduce at this
  rw [div_le_iff₀ (by positivity)] at this
  push_cast at this
  rw [mul_assoc, ← pow_succ']; exact this

end GeneralLinearForms.Proofs₂.FiniteTemperedness_good
