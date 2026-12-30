import Mathlib
namespace AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
noncomputable section

def sqrtBinomialVariance (n x : ℝ) : ℝ := Real.sqrt (x * (1 - x / n))
def quarterLogOdds (n x : ℝ) : ℝ := (Real.log x - Real.log (n - x)) / 4
def quarterLogOddsSubRatio (n x : ℝ) : ℝ := quarterLogOdds n x - x / n

theorem hasDerivAt_quarterLogOddsSubRatio_comb (n t y : ℝ) (hy : 0 < y) (hyn : y < n) :
    HasDerivAt (fun u => quarterLogOddsSubRatio n u - 2 * t * sqrtBinomialVariance n u + t ^ 2 * u)
      (((1 - 2 * y / n) / (2 * Real.sqrt (y * (1 - y / n))) - t) ^ 2) y := by
  have hn : 0 < n := hy.trans hyn
  have hny : n - y ≠ 0 := by linarith
  have hq : 0 < y * (1 - y / n) := by
    apply mul_pos hy
    rw [sub_pos, div_lt_one hn]
    exact hyn
  have hq' : HasDerivAt (fun u => u * (1 - u / n)) (1 - 2 * y / n) y := by
    have := (hasDerivAt_id' y).mul ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).div_const n))
    exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hphi := hq'.sqrt hq.ne'
  have hl1 := Real.hasDerivAt_log hy.ne'
  have hl2 := ((hasDerivAt_id' y).const_sub n).log hny
  have hL := (hl1.sub hl2).div_const 4
  have hF := ((hL.sub ((hasDerivAt_id' y).div_const n)).sub (hphi.const_mul (2 * t))).add
    ((hasDerivAt_id' y).const_mul (t ^ 2))
  have hs0 : 0 < Real.sqrt (y * (1 - y / n)) := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt (y * (1 - y / n)) ^ 2 = y * (1 - y / n) := Real.sq_sqrt hq.le
  have hA : ((1 - 2 * y / n) / (2 * Real.sqrt (y * (1 - y / n)))) ^ 2
      = (y⁻¹ - (-1) / (n - y)) / 4 - 1 / n := by
    rw [div_pow, mul_pow, hs2]
    have h1 : 1 - y / n = (n - y) / n := by field_simp
    rw [h1]
    field_simp
    ring
  exact hF.congr_deriv (by linear_combination (-1 : ℝ) * hA)

theorem auxiliary_key_relation (n x x' : ℝ) (h0 : 0 < x) (hxx : x < x') (hx' : x' < n) :
    (sqrtBinomialVariance n x' - sqrtBinomialVariance n x) ^ 2 ≤ (x' - x) * (quarterLogOddsSubRatio n x' - quarterLogOddsSubRatio n x) := by
  set t := (sqrtBinomialVariance n x' - sqrtBinomialVariance n x) / (x' - x) with ht
  have hd : 0 < x' - x := by linarith
  have hder : ∀ y ∈ Set.Icc x x', HasDerivAt (fun u => quarterLogOddsSubRatio n u - 2 * t * sqrtBinomialVariance n u + t ^ 2 * u)
      (((1 - 2 * y / n) / (2 * Real.sqrt (y * (1 - y / n))) - t) ^ 2) y :=
    fun y hy => hasDerivAt_quarterLogOddsSubRatio_comb n t y (by linarith [hy.1]) (by linarith [hy.2])
  have hmono : MonotoneOn (fun u => quarterLogOddsSubRatio n u - 2 * t * sqrtBinomialVariance n u + t ^ 2 * u) (Set.Icc x x') := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x x')
      (f' := fun y => ((1 - 2 * y / n) / (2 * Real.sqrt (y * (1 - y / n))) - t) ^ 2)
    · exact fun y hy => (hder y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hder y (interior_subset hy)).hasDerivWithinAt
    · intro y _
      exact sq_nonneg _
  have hF := hmono (Set.left_mem_Icc.mpr hxx.le) (Set.right_mem_Icc.mpr hxx.le) hxx.le
  simp only at hF
  have htd : t * (x' - x) = sqrtBinomialVariance n x' - sqrtBinomialVariance n x := by
    rw [ht]
    field_simp
  have h2 : 2 * t * (sqrtBinomialVariance n x' - sqrtBinomialVariance n x) = 2 * t ^ 2 * (x' - x) := by
    rw [← htd]
    ring
  have hF' : t ^ 2 * (x' - x) ≤ quarterLogOddsSubRatio n x' - quarterLogOddsSubRatio n x := by nlinarith
  rw [← htd]
  calc (t * (x' - x)) ^ 2 = (x' - x) * (t ^ 2 * (x' - x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF' hd.le

end
end AbsoluteGrothendieck.ConfigurationProductFibres.ChainInequality
