import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ChainInequality.DerivativeInequalityKey
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
noncomputable section

theorem quarterLogOdds_mono (n a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < n) : quarterLogOdds n a ≤ quarterLogOdds n b := by
  unfold quarterLogOdds
  have h1 := Real.log_le_log ha hab
  have h2 := Real.log_le_log (by linarith : 0 < n - b) (by linarith : n - b ≤ n - a)
  linarith

theorem L_nonpos (n x : ℝ) (hx : 0 < x) (h2 : 2 * x ≤ n) : quarterLogOdds n x ≤ 0 := by
  unfold quarterLogOdds
  have := Real.log_le_log hx (by linarith : x ≤ n - x)
  linarith

theorem sqrtBinomialVariance_sq (n x : ℝ) (hx : 0 ≤ x) (hxn : x ≤ n) : sqrtBinomialVariance n x ^ 2 = x * (1 - x / n) := by
  unfold sqrtBinomialVariance
  apply Real.sq_sqrt
  apply mul_nonneg hx
  rcases hxn.eq_or_lt with h | h
  · subst h
    by_cases h0 : x = 0
    · simp [h0]
    · rw [div_self h0]; simp
  · have : 0 < n := lt_of_le_of_lt hx h
    rw [sub_nonneg, div_le_one this]
    exact h.le

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
