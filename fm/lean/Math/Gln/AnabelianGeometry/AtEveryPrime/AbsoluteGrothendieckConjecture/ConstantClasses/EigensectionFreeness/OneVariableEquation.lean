import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.OneVariableEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic


namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem fr_hol_zero_atEveryPrime {n : ℕ} (b : D.K) (hb : ∀ a, expConvergenceRadius p ≤ ‖b - D.β a‖ * D.r n) {f : PowerSeries D.K}
    (hf : IsHolomorphicOverRadius D.β (D.r n) f) (hE : PowerSeries.derivative (R := D.K) f = PowerSeries.C b * f) : f = 0 := by
  have hr := D.r_pos n
  obtain ⟨c, -, -, hc, hc'⟩ := D.r_val n
  obtain ⟨Ξ, -, -, h1, h2, -⟩ := (D.hInd D.K D.io h D.β D.io_norm D.β_lin).2 (D.r n) hr ⟨c, hc⟩ hc'
  obtain ⟨g, hg⟩ := h1 f hf
  have h3 := fr_rep_der hr hg b
  rw [hE, sub_self] at h3
  rw [hg.1]
  refine Finset.sum_eq_zero fun a ha => ?_
  have h4 := solution_of_derivative_equation _ (sub_eq_zero.1 (h2 _ h3 a ha))
  by_cases h0 : PowerSeries.coeff 0 (g a) = 0
  · rw [h4, h0]; simp
  · exfalso
    have h5 : es (b - D.β a) ∈ TT D.K (D.r n) := by
      have := mul_mem (fr_C_TT hr (PowerSeries.coeff 0 (g a))⁻¹) ((fr_TT_iff hr _).2 (hg.2 a ha))
      rwa [h4, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul] at this
    rw [fr_TT_iff hr] at h5
    simp only [Conv, coeff_expSeries_eq_pow_div_factorial₂] at h5
    exact absurd (fr_exp_div D.norm_p hr.le h5) (not_lt.2 (hb a))

end

end AbsoluteGrothendieck.ConstantClassPlane.Free
