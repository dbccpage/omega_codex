import Gln.ForMathlib.Analysis.PowMulExp
import Gln.ForMathlib.Complements

namespace Science.Perron

open Real

lemma le_sqrt_log {x : ℝ} (hx : 2 ≤ x) : 4 / 5 ≤ √(log x) := by
  refine le_sqrt_of_sq_le ?_
  linarith [log_two_gt_d9, log_le_log two_pos hx]

lemma mul_exp_mono {c t x : ℝ} (hc : c ≤ 1) (ht : 2 ≤ t) (htx : t ≤ x) :
    t * exp (-c * √(log t)) ≤ x * exp (-c * √(log x)) := by
  have h1 := le_sqrt_log ht
  have h2 : √(log t) ≤ √(log x) := sqrt_le_sqrt (log_le_log (by linarith) htx)
  have e : ∀ y : ℝ, 2 ≤ y → y * exp (-c * √(log y)) = exp (√(log y) ^ 2 - c * √(log y)) := fun y hy => by
    rw [sq_sqrt (log_nonneg (by linarith)), sub_eq_add_neg, exp_add, exp_log (by linarith), neg_mul]
  rw [e t ht, e x (by linarith), exp_le_exp]
  nlinarith

lemma one_le_mul_exp {c x : ℝ} (hc : c ≤ 4 / 5) (hx : 2 ≤ x) : 1 ≤ x * exp (-c * √(log x)) := by
  have h1 := le_sqrt_log hx
  have e : x * exp (-c * √(log x)) = exp (√(log x) ^ 2 - c * √(log x)) := by
    rw [sq_sqrt (log_nonneg (by linarith)), sub_eq_add_neg, exp_add, exp_log (by linarith), neg_mul]
  rw [e]
  exact one_le_exp (by nlinarith)

lemma exp_le_exp_of_le {c c' : ℝ} (h : c' ≤ c) (x : ℝ) : exp (-c * √(log x)) ≤ exp (-c' * √(log x)) :=
  exp_le_exp.2 (by nlinarith [sqrt_nonneg (log x)])

lemma exists_sqrt_mul_log_le : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    √x * log x ≤ C * x * exp (-(1 / 5) * √(log x)) := by
  obtain ⟨C, hC, h⟩ := exists_pow_mul_exp_le 2 (c := 2 / 5) (by norm_num)
  refine ⟨C, hC, fun x hx => ?_⟩
  have h1 := le_sqrt_log hx
  have h2 := h _ (sqrt_nonneg (log x))
  have hl : √(log x) ^ 2 = log x := sq_sqrt (log_nonneg (by linarith))
  rw [hl, show (2 / 5 / 2 : ℝ) = 1 / 5 by norm_num] at h2
  have h3 : √x ≤ x * exp (-(2 / 5) * √(log x)) := by
    have e1 : √x = exp (log x / 2) := by rw [exp_half, exp_log (by linarith)]
    have e2 : x * exp (-(2 / 5) * √(log x)) = exp (log x + -(2 / 5) * √(log x)) := by
      rw [exp_add, exp_log (by linarith)]
    rw [e1, e2, exp_le_exp]; nlinarith
  have hl0 : 0 ≤ log x := log_nonneg (by linarith)
  calc _ ≤ x * exp (-(2 / 5) * √(log x)) * log x := by gcongr
    _ = x * (log x * exp (-(2 / 5) * √(log x))) := by ring
    _ ≤ x * (C * exp (-(1 / 5) * √(log x))) := by gcongr
    _ = _ := by ring

end Science.Perron
