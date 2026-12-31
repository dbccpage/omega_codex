import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
noncomputable section
open Polynomial

theorem norm_sum_lt_of_forall_lt {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} (s : Finset ι)
    (f : ι → K) {C : ℝ} (hC : 0 < C) (h : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs, hC]
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt hle (h i hi)

theorem norm_sum_le_of_forall_norm_le₃ {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} (s : Finset ι)
    (f : ι → K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem root_le_one {K : Type} [NormedField K] [IsUltrametricDist K] {R : Type} [CommRing R]
    (φ : R →+* K) (P : R[X]) (hP : P.Monic) (hc : ∀ n : ℕ, ‖φ (P.coeff n)‖ ≤ 1) (x : K)
    (hx : P.eval₂ φ x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set n := P.natDegree with hn
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, ← hn, hP.coeff_natDegree, map_one, one_mul]
    at hx
  have hxn : x ^ n = -∑ i ∈ Finset.range n, φ (P.coeff i) * x ^ i := by
    linear_combination hx
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0] at hxn
    simp at hxn
  · have hle : ‖∑ i ∈ Finset.range n, φ (P.coeff i) * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
      apply norm_sum_le_of_forall_norm_le₃ _ _ (by positivity)
      intro i hi
      rw [norm_mul, norm_pow]
      have hi' : i ≤ n - 1 := by
        have := Finset.mem_range.mp hi
        omega
      calc ‖φ (P.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) := by
            apply mul_le_mul (hc i) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
        _ = ‖x‖ ^ (n - 1) := one_mul _
    have h1 : ‖x ^ n‖ = ‖x‖ ^ n := norm_pow _ _
    rw [hxn, norm_neg] at h1
    have h2 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (by omega)
    linarith

end
end AbsoluteGrothendieck.WittFrames.AlgebraicClosedness
