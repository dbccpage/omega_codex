import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Rationality.EntireFactorBound

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityEntireFactor

theorem main : GeneralLinearForms.GammaMultiplicativity.EntireQuotientPeriodic → GeneralLinearForms.GammaMultiplicativity.St_per → GeneralLinearForms.GammaMultiplicativity.PolynomialGrowthLaurentPolynomial → GeneralLinearForms.GammaMultiplicativity.EntireQuotientIsLaurentPolynomial := by
  intro hidp hper hlau q A B Q E hR hE h
  have hp := hidp q A B hR
  obtain ⟨hq, _, hB, _, hB0, f, f', K, K', r, hr, hf, hf', h1, h2⟩ := hR
  obtain ⟨e, he, hEe⟩ := hper E q hq hE (fun s => periodic_of_quotient_periodic q A B E Q hq hB hB0 hE hp h s)
  obtain ⟨b, C1, hC1, hl⟩ := eventually_norm_comp_inv_le_mul_pow e f Q K r hr hf (left q A B E e f Q K r hq hB hB0 hE h hEe hf h1)
  obtain ⟨a, C2, hrb⟩ := eventually_norm_mul_pow_le_near_zero e f' Q K' r hr hf' (fne q A B f' K' r hr hq hB hB0 h2)
    (right q A B E e f' Q K' r hq hB hB0 hE h hEe hf' h2)
  obtain ⟨ρ1, hρ1, hl⟩ := Metric.eventually_nhds_iff_ball.1 hl
  obtain ⟨ρ2, hρ2, hrb⟩ := Metric.eventually_nhds_iff_ball.1 hrb
  have hm : 0 < min ρ1 ρ2 := lt_min hρ1 hρ2
  obtain ⟨P, N, hP⟩ := hlau e a b (max C1 C2) (min ρ1 ρ2) he hm
    (fun x hx hxr => (hrb x (mem_ball_zero_iff.2 (lt_of_lt_of_le hxr (min_le_right _ _))) hx).trans (le_max_right _ _))
    (fun x hx => by
      have hx0 : 0 < ‖x‖ := (inv_pos.2 hm).trans hx
      have hxn : x ≠ 0 := norm_pos_iff.1 hx0
      have h3 : ‖x⁻¹‖ < min ρ1 ρ2 := by rw [norm_inv]; exact inv_lt_of_inv_lt₀ hm hx
      have h4 := hl x⁻¹ (mem_ball_zero_iff.2 (lt_of_lt_of_le h3 (min_le_left _ _))) (inv_ne_zero hxn)
      rw [inv_inv] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  refine ⟨P, N, fun s => ?_⟩
  rw [hEe s]
  exact hP _ (xne hq _)

end GeneralLinearForms.Proofs₂.RationalityEntireFactor
