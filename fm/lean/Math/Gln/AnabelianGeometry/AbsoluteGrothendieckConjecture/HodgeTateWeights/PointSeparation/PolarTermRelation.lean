import Mathlib

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
noncomputable section

theorem false_of_single_polar_term_relation {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (O : ValuationSubring K) (c e H : ι → K) (u : K)
    (hu : u ∉ O) (i0 : ι) (hmax : ∀ i, O.valuation (c i) ≤ O.valuation (c i0)) (hc0 : c i0 ≠ 0)
    (he : ∀ i, i ≠ i0 → e i = 0) (he0 : e i0 ≠ 0) (he0O : (e i0)⁻¹ ∈ O) (hH : ∀ i, H i ∈ O)
    (hsum : ∑ i, c i * (u * e i + H i) = 0) : False := by
  have hs : ∑ i, c i * (u * e i + H i) = c i0 * e i0 * u + ∑ i, c i * H i := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [he i hi, mul_zero, mul_zero]) (by simp)]
    ring
  rw [hs] at hsum
  have hq : ∀ i, c i / c i0 ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0))]
    exact hmax i
  have hu' : u = (e i0)⁻¹ * -∑ i, c i / c i0 * H i := by
    have h1 : ∑ i, c i / c i0 * H i = (c i0)⁻¹ * ∑ i, c i * H i := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [h1]
    have h2 : ∑ i, c i * H i = -(c i0 * e i0 * u) := by linear_combination hsum
    rw [h2]
    field_simp
  apply hu
  rw [hu']
  exact mul_mem he0O (neg_mem (sum_mem fun i _ => mul_mem (hq i) (hH i)))

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
