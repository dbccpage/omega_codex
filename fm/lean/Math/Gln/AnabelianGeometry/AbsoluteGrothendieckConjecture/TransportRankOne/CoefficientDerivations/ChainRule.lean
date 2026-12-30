import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.PolynomialChainRule
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section

variable {CC : Type} [Field CC] {h : ℕ} {K C0 : Subfield CC} {D : CC → CC} {a : Fin h → PowerSeries CC}

theorem coeffChainRule_of_coeff_mem_constants (hD : isSubfieldDerivation₂ K C0 D) (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    (haK : ∀ i, a i ∈ subfieldCoeffSeries K) (F : MvPowerSeries (Fin h) CC) (hF : ∀ d, MvPowerSeries.coeff d F ∈ C0) :
    coeffDerivationChainRule D a F := by
  unfold coeffDerivationChainRule
  ext m
  set P := MvPowerSeries.truncTotal (m + 1) F with hPdef
  have hP : ∀ d, MvPolynomial.coeff d P ∈ C0 := by
    intro d
    rw [hPdef, CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs
    · exact hF d
    · exact zero_mem _
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_map_subtype_eq P hP
  have hCR := coeffChainRule_polynomial hD ha0 haK Q
  unfold coeffDerivationChainRule at hCR
  rw [hQ] at hCR
  have hL : PowerSeries.coeff m (CoefficientwiseDerivation₂ D (MvPowerSeries.subst a F)) =
      PowerSeries.coeff m (CoefficientwiseDerivation₂ D (MvPowerSeries.subst a (P : MvPowerSeries (Fin h) CC))) := by
    simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk]
    rw [subst_trunc ha0 F le_rfl]
  rw [hL, hCR, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : PowerSeries.constantCoeff (CoefficientwiseDerivation₂ D (a i)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha0 i, isSubfieldDerivation_map_zero hD]
  refine (coeff_mul_eq_of_coeff_eq_below hw m fun k hk => ?_).symm
  have hsplit : CompatibilityTheory.MvPowerSeries.pderiv (R := CC) i F = CompatibilityTheory.MvPowerSeries.pderiv (R := CC) i (F - (P : MvPowerSeries (Fin h) CC)) +
      CompatibilityTheory.MvPowerSeries.pderiv (R := CC) i (P : MvPowerSeries (Fin h) CC) := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit, MvPowerSeries.subst_add (hasSubst_of_constantCoeff_eq_zero ha0), map_add, subst_ord ha0 k, zero_add]
  intro d hd
  rw [MvPowerSeries.coeff_pderiv, map_sub, CompatibilityTheory.MvPolynomial.coeff_coe, hPdef, CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_ite,
    if_pos, sub_self, zero_mul]
  rw [map_add, Finsupp.degree_single]
  omega

end
end AbsoluteGrothendieck.TransportRankOne.Der
