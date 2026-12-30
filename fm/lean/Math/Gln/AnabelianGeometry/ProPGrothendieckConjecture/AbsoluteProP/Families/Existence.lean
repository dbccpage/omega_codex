import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
theorem ex_le {u : K} (h : ‖u‖ = 1) : ‖Algebra.norm ℚ_[p] u‖ ≤ 1 := by
  have := FiniteDimensional.proper ℚ_[p] K
  have c : Continuous (Algebra.norm ℚ_[p] : K → ℚ_[p]) := by
    rw [funext (Algebra.norm_eq_matrix_det (Module.finBasis ℚ_[p] K))]
    exact (Algebra.leftMulMatrix (Module.finBasis ℚ_[p] K)).toLinearMap.continuous_of_finiteDimensional.matrix_det
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : K) 1).exists_bound_of_continuousOn c.continuousOn
  by_contra! o
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt C o
  exact l.not_ge (by simpa using hC (u ^ n) (by simp [h]))
theorem ex_one {u : K} (h : ‖u‖ = 1) : ‖Algebra.norm ℚ_[p] u‖ = 1 := by
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (h ▸ one_ne_zero)
  have a := ex_le (p := p) (u := u⁻¹) (by simp [h])
  rw [Algebra.norm_inv, norm_inv, inv_le_one₀ (norm_pos_iff.2 (Algebra.norm_ne_zero_iff.2 u0))] at a
  exact (ex_le h).antisymm a
theorem ex_of : E1 → E2 → FullPointExists := by
  classical
  intro e1 e2 p hp K _ _ _ p2 nd d3
  obtain ⟨x, a, b, h⟩ := (em _).elim (e1 p K p2 nd d3) (e2 p K p2 nd d3)
  refine ⟨x, fun i y r e => ?_⟩
  rw [Finset.prod_pair zero_ne_one, map_zero, map_one, sub_zero] at e
  have n : ‖x ^ i 0 * (x - 1) ^ i 1‖ = 1 := by simp [a, b]
  have y0 : algebraMap ℚ_[p] K (Algebra.norm ℚ_[p] y) ≠ 0 := (map_ne_zero _).2 (Algebra.norm_ne_zero_iff.2 (by
    rintro rfl
    simp [e, hp.out.ne_zero] at n))
  obtain ⟨k, l⟩ := h (i 0 * Module.finrank ℚ_[p] K) (i 1 * Module.finrank ℚ_[p] K) (y ^ Module.finrank ℚ_[p] K / algebraMap ℚ_[p] K (Algebra.norm ℚ_[p] y)) _ (ex_one n) (by
    rw [pow_mul, pow_mul, ← mul_pow, e, map_mul, map_pow, Algebra.norm_algebraMap, map_mul, map_pow, map_pow, div_pow]
    field_simp
    ring)
  simpa using ⟨(hp.out.dvd_mul.1 k).resolve_right nd, (hp.out.dvd_mul.1 l).resolve_right nd⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
