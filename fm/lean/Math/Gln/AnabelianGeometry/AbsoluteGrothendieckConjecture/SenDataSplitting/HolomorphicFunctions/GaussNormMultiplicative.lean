import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.GaussNorm

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : ℝ} {f g : PowerSeries CC}

theorem discGaussNorm_mul (hr : 0 < r) (hf : Conv r f) (hg : Conv r g) :
    discGaussNorm₂ r (f * g) = discGaussNorm₂ r f * discGaussNorm₂ r g := by
  classical
  by_cases hf0 : f = 0
  · simp [hf0, discGaussNorm_zero]
  by_cases hg0 : g = 0
  · simp [hg0, discGaussNorm_zero]
  refine le_antisymm (discGaussNorm_mul_le₂ hr.le hf hg) ?_
  obtain ⟨i, hi, hi'⟩ := exists_least_eq_discGaussNorm hr hf hf0
  obtain ⟨j, hj, hj'⟩ := exists_least_eq_discGaussNorm hr hg hg0
  have hF := discGaussNorm_pos hr hf hf0
  have hG := discGaussNorm_pos hr hg hg0
  have hrij := pow_pos hr (i + j)
  set x := PowerSeries.coeff i f * PowerSeries.coeff j g with hx
  have hxw : ‖x‖ * r ^ (i + j) = discGaussNorm₂ r f * discGaussNorm₂ r g := by
    rw [hx, norm_mul, pow_add, mul_mul_mul_comm, hi, hj]
  set s := Finset.HasAntidiagonal.antidiagonal (i + j) with hs
  have hmem : (i, j) ∈ s := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hrest : ∀ q ∈ s.erase (i, j), ‖PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g‖ < ‖x‖ := by
    intro q hq
    rw [Finset.mem_erase] at hq
    have hq1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq.2
    rw [← mul_lt_mul_iff_of_pos_right hrij, hxw, norm_mul, ← hq1, pow_add, mul_mul_mul_comm]
    rcases lt_trichotomy q.1 i with h1 | h1 | h1
    · exact (mul_le_mul_of_nonneg_left (le_discGaussNorm hg _) (by positivity)).trans_lt (mul_lt_mul_of_pos_right (hi' _ h1) hG)
    · exfalso; apply hq.1; ext
      · exact h1
      · simp only; omega
    · have h2 : q.2 < j := by omega
      exact mul_lt_mul' (le_discGaussNorm hf _) (hj' _ h2) (by positivity) hF
  have hsum : PowerSeries.coeff (i + j) (f * g) = x + ∑ q ∈ s.erase (i, j),
      PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g := by
    rw [PowerSeries.coeff_mul, ← hs, ← Finset.add_sum_erase s _ hmem]
  have hlt : ‖∑ q ∈ s.erase (i, j), PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g‖ < ‖x‖ := by
    rcases (s.erase (i, j)).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, norm_zero]
      have : 0 < ‖x‖ * r ^ (i + j) := by rw [hxw]; positivity
      exact pos_of_mul_pos_left this (pow_nonneg hr.le _)
    · obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun q : ℕ × ℕ => PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g)
      exact hle.trans_lt (hrest q hq)
  have hnorm : ‖PowerSeries.coeff (i + j) (f * g)‖ = ‖x‖ := by
    rw [hsum, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  calc discGaussNorm₂ r f * discGaussNorm₂ r g = ‖PowerSeries.coeff (i + j) (f * g)‖ * r ^ (i + j) := by rw [hnorm, hxw]
    _ ≤ discGaussNorm₂ r (f * g) := le_discGaussNorm (fn_conv_mul hr.le hf hg) _

theorem discGaussNorm_iterate_derivative (hr : 0 < r) (hf : Conv r f) (k : ℕ) :
    discGaussNorm₂ r ((PowerSeries.derivative (R := CC))^[k] f) * r ^ k ≤ ‖((k.factorial : ℕ) : CC)‖ * discGaussNorm₂ r f := by
  rw [← le_div_iff₀ (pow_pos hr k)]
  refine discGaussNorm_le (by have := discGaussNorm_nonneg₂ hr.le f; positivity) fun n => ?_
  rw [le_div_iff₀ (pow_pos hr k), PowerSeries.coeff_iterate_derivative, Nat.ascFactorial_eq_factorial_mul_choose]
  rw [Nat.cast_mul, norm_mul, norm_mul]
  have h1 : ‖(((n + k).choose k : ℕ) : CC)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one CC _
  have h2 := le_discGaussNorm hf (n + k)
  calc ‖((k.factorial : ℕ) : CC)‖ * ‖(((n + k).choose k : ℕ) : CC)‖ * ‖PowerSeries.coeff (n + k) f‖ * r ^ n * r ^ k
      = ‖((k.factorial : ℕ) : CC)‖ * (‖(((n + k).choose k : ℕ) : CC)‖ * (‖PowerSeries.coeff (n + k) f‖ * r ^ (n + k))) := by
        rw [pow_add]; ring
    _ ≤ ‖((k.factorial : ℕ) : CC)‖ * (1 * discGaussNorm₂ r f) := by
        gcongr
    _ = ‖((k.factorial : ℕ) : CC)‖ * discGaussNorm₂ r f := by ring
end
end AbsoluteGrothendieck.W71.Fn
