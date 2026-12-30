import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Science.Calculus

theorem hasSum_zeta_re {s : ℝ} (hs : 1 < s) : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ s) (riemannZeta s).re := by
  have h : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ s := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs)
  have c (k : ℕ) : ((1 / ((k : ℝ) + 1) ^ s : ℝ) : ℂ) = 1 / ((k : ℂ) + 1) ^ (s : ℂ) := by
    simp [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ k + 1)]
  simpa only [zeta_eq_tsum_one_div_nat_add_one_cpow (show 1 < (s : ℂ).re from hs), ← c, ← Complex.ofReal_tsum,
    Complex.ofReal_re] using h.hasSum

end Science.Calculus
