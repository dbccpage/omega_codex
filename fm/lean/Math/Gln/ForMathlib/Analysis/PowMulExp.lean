import Mathlib.Analysis.SpecialFunctions.Exp

namespace Science.Perron

open Real

lemma exists_pow_mul_exp_le (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → u ^ m * exp (-c * u) ≤ C * exp (-(c / 2) * u) := by
  refine ⟨m.factorial / (c / 2) ^ m, by positivity, fun u hu => ?_⟩
  have h := pow_div_factorial_le_exp (c / 2 * u) (by positivity) m
  have e : exp (-(c / 2) * u) = exp (c / 2 * u) * exp (-c * u) := by rw [← exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  gcongr
  calc u ^ m = m.factorial / (c / 2) ^ m * ((c / 2 * u) ^ m / m.factorial) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr

end Science.Perron
