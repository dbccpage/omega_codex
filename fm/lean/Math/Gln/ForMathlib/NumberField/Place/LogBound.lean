import Gln.ForMathlib.Height.Absolute
import Gln.ForMathlib.NumberField.Place.Average
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Real

namespace NumberField.Place

variable {F : Type*} [Field F] [NumberField F] (w : Place F) {m n N N' : ℕ}

noncomputable def absLogAbs (N : ℕ) : ℝ := |log (w.abs N)|

@[bound]
theorem absLogAbs_nonneg (N : ℕ) : 0 ≤ w.absLogAbs N := abs_nonneg _

theorem absLogAbs_eq_arch_mul_log_sub_log_abs (N : ℕ) :
    w.absLogAbs N = w.arch * (2 * log N) - log (w.abs N) := by
  unfold absLogAbs
  cases w with
  | infinite v =>
    have abs_eq : (infinite v).abs N = N := by simp
    rw [abs_eq, abs_of_nonneg (log_natCast_nonneg N), arch_infinite]
    ring
  | finite v =>
    have le_one : (finite v).abs N ≤ 1 := by simpa using (finite v).abs_natCast_le N
    simp [log_nonpos (apply_nonneg _ _) le_one]

theorem absLogAbs_mul (hN : N ≠ 0) (hN' : N' ≠ 0) :
    w.absLogAbs (N * N') = w.absLogAbs N + w.absLogAbs N' := by
  simp [absLogAbs_eq_arch_mul_log_sub_log_abs, log_mul, hN, hN']
  ring

theorem absLogAbs_le_of_dvd (hN' : N' ≠ 0) (dvd : N ∣ N') : w.absLogAbs N ≤ w.absLogAbs N' := by
  obtain ⟨m, rfl⟩ := dvd
  rw [w.absLogAbs_mul (left_ne_zero_of_mul hN') (right_ne_zero_of_mul hN')]
  exact le_add_of_nonneg_right (w.absLogAbs_nonneg m)

theorem valueGroupStep_le_absLogAbs (hN : N ≠ 0) (hw : w.abs N ≠ 1) :
    w.valueGroupStep ≤ w.absLogAbs N :=
  w.valueGroupStep_le (by simp [absLogAbs])
    (abs_pos.2 (log_ne_zero_of_pos_of_ne_one (w.abs.pos (Nat.cast_ne_zero.2 hN)) hw))

theorem exists_abs_eq_exp_absLogAbs (hN : N ≠ 0) : ∃ c : F, w.abs c = exp (w.absLogAbs N) := by
  have pos := w.abs.pos (Nat.cast_ne_zero.2 hN)
  obtain eq | eq := abs_choice (log (w.abs N))
  · exact ⟨N, by rw [absLogAbs, eq, exp_log pos]⟩
  · exact ⟨(N : F)⁻¹, by rw [absLogAbs, eq, exp_neg, exp_log pos, map_inv₀]⟩

theorem pow_arch_le_exp_absLogAbs (N : ℕ) : (N : ℝ) ^ w.arch ≤ exp (w.absLogAbs N) := by
  cases w with
  | infinite v =>
    simpa [absLogAbs] using (le_exp_log (N : ℝ)).trans (exp_le_exp.mpr (le_abs_self _))
  | finite v => simp [absLogAbs]

theorem pow_arch_div_le_exp_absLogAbs (hN : N ≠ 0) (dvd : m * n ∣ N) :
    (m : ℝ) ^ w.arch / w.abs n ≤ exp (w.absLogAbs N) := by
  obtain ⟨hm, hn⟩ := mul_ne_zero_iff.1 (ne_zero_of_dvd_ne_zero hN dvd)
  have inv_le : (w.abs n)⁻¹ ≤ exp (w.absLogAbs n) :=
    (le_exp_log _).trans (by simpa [absLogAbs] using neg_le_abs _)
  grw [← w.absLogAbs_le_of_dvd hN dvd, w.absLogAbs_mul hm hn, exp_add, div_eq_mul_inv, inv_le,
    w.pow_arch_le_exp_absLogAbs m]

@[fun_prop]
theorem hasFiniteSupport_absLogAbs (N : ℕ) :
    Function.HasFiniteSupport fun w : Place F ↦ w.absLogAbs N :=
  (hasFiniteSupport_log_abs _).fun_comp abs_zero

theorem placeAverage_absLogAbs (N : ℕ) :
    placeAverage (fun w : Place F ↦ w.absLogAbs N) = 2 * log N := by
  simp only [absLogAbs_eq_arch_mul_log_sub_log_abs]
  rw [placeAverage_sub, placeAverage_arch_mul, placeAverage_log_abs, sub_zero]

end NumberField.Place
