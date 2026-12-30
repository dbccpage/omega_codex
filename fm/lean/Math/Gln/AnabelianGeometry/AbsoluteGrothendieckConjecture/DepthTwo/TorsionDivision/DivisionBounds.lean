import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.DerivationMonomials

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem one_le_p_mul_radius_pow (k : ℕ) : 1 ≤ (p : ℝ) * torsionPointRadius p k ^ (p ^ k) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc (1 : ℝ) = p * (p : ℝ)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_le_torsionPointRadius_pow_key p k) hp.le

theorem norm_coeff_monomialDivQuotRem_le (k j : ℕ) :
    (∀ l, ‖(monomialDivQuotRem p (p ^ k) j).2.coeff l‖ * torsionPointRadius p k ^ l ≤ torsionPointRadius p k ^ j) ∧
      ∀ l, ‖(monomialDivQuotRem p (p ^ k) j).1.coeff l‖ * torsionPointRadius p k ^ l ≤ (p : ℝ) * torsionPointRadius p k ^ j :=
  monomialDivQuotRem_bound p (pow_pos (Fact.out : p.Prime).pos k) (rho_radius_pos p k) (onePlusXPowSubOne_bound p k)
    (one_le_p_mul_radius_pow p k) j

theorem R_natDeg (k j : ℕ) : (monomialDivQuotRem p (p ^ k) j).2.natDegree < p ^ k := by
  have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have : (monomialDivQuotRem p (p ^ k) j).2.natDegree ≤ p ^ k - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun e he => coeff_monomialDivQuotRem_snd_eq_zero p hN j e (by omega)
  omega

theorem summable_coeff_mul_remainder {h k : ℕ} {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k)) (i : Fin h) {z : Fin h → ℂ_[p]}
    (hz : ∀ m, ‖z m‖ ≤ torsionPointRadius p k) (l : ℕ) :
    Summable fun M : Fin h →₀ ℕ =>
      MvPowerSeries.coeff M f * ((monomialDivQuotRem p (p ^ k) (M i)).2.coeff l * monomialEraseCoord p i M z) := by
  have hρ := rho_radius_pos p k
  refine summable_of_norm_le_tateAlgebra_coeff p ((torsionPointRadius p k ^ l)⁻¹) hf fun M => ?_
  have hR : ‖(monomialDivQuotRem p (p ^ k) (M i)).2.coeff l‖ ≤ torsionPointRadius p k ^ M i * (torsionPointRadius p k ^ l)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (norm_coeff_monomialDivQuotRem_le p k (M i)).1 l
  rw [norm_mul, norm_mul, prod_pow_eq_mul_prod_erase i (⇑M)]
  calc ‖MvPowerSeries.coeff M f‖ * (‖(monomialDivQuotRem p (p ^ k) (M i)).2.coeff l‖ * ‖monomialEraseCoord p i M z‖)
      ≤ ‖MvPowerSeries.coeff M f‖ * ((torsionPointRadius p k ^ M i * (torsionPointRadius p k ^ l)⁻¹) *
          ∏ m ∈ Finset.univ.erase i, torsionPointRadius p k ^ M m) := by
        gcongr
        exact monomialEraseCoord_norm p i M hz
    _ = _ := by ring

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
