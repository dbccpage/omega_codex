import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a5_x3

variable {q : ℕ}

theorem log_q_pos (hq : 1 < q) : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)

theorem q_ne (hq : 1 < q) : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)

theorem clog_q (hq : 1 < q) : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]

theorem cpow_q (hq : 1 < q) (w : ℂ) : (q : ℂ) ^ w = Complex.exp ((Real.log (q : ℝ) : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (q_ne hq), clog_q hq]

theorem norm_q_cpow (hq : 1 < q) (s : ℂ) : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp

theorem q_cpow_ne (hq : 1 < q) (s : ℂ) : (q : ℂ) ^ (-s) ≠ 0 := by
  rw [cpow_q hq]; exact Complex.exp_ne_zero _

theorem zpow_cpow (hq : 1 < q) (k : ℤ) (s : ℂ) :
    ((((q : ℝ) ^ k : ℝ)) : ℂ) ^ s = ((q : ℂ) ^ (-s)) ^ (-k) := by
  have hpos : (0 : ℝ) < (q : ℝ) ^ k := zpow_pos (by exact_mod_cast (by omega : 0 < q)) k
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
    Real.log_zpow, cpow_q hq, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem surj (hq : 1 < q) (z : ℂ) (hz : z ≠ 0) :
    ∃ s : ℂ, (q : ℂ) ^ (-s) = z ∧ s.re = -Real.log ‖z‖ / Real.log (q : ℝ) := by
  have hl := log_q_pos hq
  refine ⟨-Complex.log z / (Real.log (q : ℝ) : ℂ), ?_, ?_⟩
  · rw [cpow_q hq]
    have hl' : (Real.log (q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have : (Real.log (q : ℝ) : ℂ) * -(-Complex.log z / (Real.log (q : ℝ) : ℂ)) = Complex.log z := by
      field_simp
    rw [this, Complex.exp_log hz]
  · rw [Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]

theorem inert_cpow (y : ℕ) (hy : 1 < y) (s : ℂ) : (y : ℂ) ^ (-(2 * s)) = ((y ^ 2 : ℕ) : ℂ) ^ (-s) := by
  have h2 : 1 < y ^ 2 := by nlinarith
  rw [cpow_q hy, cpow_q h2]
  congr 1
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

theorem dual_cpow (y : ℕ) (hy : 1 < y) (s : ℂ) :
    (y : ℂ) ^ (-(1 - 2 * s)) = (y : ℂ) ^ (-1 : ℂ) / (y : ℂ) ^ (-(2 * s)) := by
  rw [cpow_q hy, cpow_q hy, cpow_q hy, ← Complex.exp_sub]
  congr 1
  ring

theorem re_gt_iff (hq : 1 < q) (s : ℂ) (C : ℝ) : C < s.re ↔ ‖(q : ℂ) ^ (-s)‖ < (q : ℝ) ^ (-C) := by
  rw [norm_q_cpow hq, Real.rpow_lt_rpow_left_iff (by exact_mod_cast hq)]
  constructor <;> intro h <;> linarith

theorem re_lt_iff (hq : 1 < q) (s : ℂ) (C : ℝ) : s.re < C ↔ (q : ℝ) ^ (-C) < ‖(q : ℂ) ^ (-s)‖ := by
  rw [norm_q_cpow hq, Real.rpow_lt_rpow_left_iff (by exact_mod_cast hq)]
  constructor <;> intro h <;> linarith

theorem surj' (hq : 1 < q) (z : ℂ) (hz : z ≠ 0) : ∃ s : ℂ, (q : ℂ) ^ (-s) = z :=
  (surj hq z hz).imp fun _ h => h.1

end ArtinGaloisProofs.a5_x3
