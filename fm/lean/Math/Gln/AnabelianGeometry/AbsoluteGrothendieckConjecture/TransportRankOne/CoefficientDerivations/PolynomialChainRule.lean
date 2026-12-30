import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.Substitution

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section

variable {CC : Type} [Field CC] {h : ℕ} {K C0 : Subfield CC} {D : CC → CC} {a : Fin h → PowerSeries CC}

def coeffDerivationChainRule (D : CC → CC) (a : Fin h → PowerSeries CC) (F : MvPowerSeries (Fin h) CC) : Prop :=
  CoefficientwiseDerivation₂ D (MvPowerSeries.subst a F) = ∑ i, MvPowerSeries.subst a (MvPowerSeries.pderiv (R := CC) i F) * CoefficientwiseDerivation₂ D (a i)

theorem subst_zero_of_constantCoeff_eq_zero₂ (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) :
    MvPowerSeries.subst a (0 : MvPowerSeries (Fin h) CC) = 0 := by
  have := MvPowerSeries.subst_add (R := CC) (hasSubst_of_constantCoeff_eq_zero ha0) 0 0
  rw [add_zero] at this
  linear_combination -this

theorem subst_one_of_constantCoeff_eq_zero (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) :
    MvPowerSeries.subst a (1 : MvPowerSeries (Fin h) CC) = 1 := by
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero ha0) (R := CC), map_one]

theorem exists_mvPolynomial_map_subtype_eq (P : MvPolynomial (Fin h) CC) (hP : ∀ d, MvPolynomial.coeff d P ∈ C0) :
    ∃ Q : MvPolynomial (Fin h) C0, MvPolynomial.map C0.subtype Q = P := by
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨MvPolynomial.coeff d P, hP d⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, Subfield.subtype_apply]
  exact P.as_sum.symm

theorem coeff_coe_map_subtype_mem (hD : isSubfieldDerivation₂ K C0 D) (Q : MvPolynomial (Fin h) C0) (d : Fin h →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPolynomial.map C0.subtype Q : MvPolynomial (Fin h) CC) : MvPowerSeries (Fin h) CC) ∈ K := by
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact hD.1 (MvPolynomial.coeff d Q).2

theorem coeffChainRule_polynomial (hD : isSubfieldDerivation₂ K C0 D) (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    (haK : ∀ i, a i ∈ subfieldCoeffSeries K) (Q : MvPolynomial (Fin h) C0) :
    coeffDerivationChainRule D a ((MvPolynomial.map C0.subtype Q : MvPolynomial (Fin h) CC) : MvPowerSeries (Fin h) CC) := by
  induction Q using MvPolynomial.induction_on with
  | C x =>
    unfold coeffDerivationChainRule
    rw [MvPolynomial.map_C, MvPolynomial.coe_C, MvPowerSeries.subst_C]
    simp only [MvPowerSeries.pderiv_C, subst_zero_of_constantCoeff_eq_zero₂ ha0, zero_mul, Finset.sum_const_zero]
    exact coefficientwiseDerivation_C hD x.2
  | add Q1 Q2 h1 h2 =>
    unfold coeffDerivationChainRule at *
    rw [map_add, MvPolynomial.coe_add, MvPowerSeries.subst_add (hasSubst_of_constantCoeff_eq_zero ha0),
      coeffDerivation_add₂ hD (subst_mem_subfieldCoeffSeries ha0 haK (coeff_coe_map_subtype_mem hD Q1)) (subst_mem_subfieldCoeffSeries ha0 haK (coeff_coe_map_subtype_mem hD Q2)), h1, h2]
    simp only [map_add, MvPowerSeries.subst_add (hasSubst_of_constantCoeff_eq_zero ha0), add_mul, Finset.sum_add_distrib]
  | mul_X Q1 j h1 =>
    unfold coeffDerivationChainRule at *
    set f := ((MvPolynomial.map C0.subtype Q1 : MvPolynomial (Fin h) CC) : MvPowerSeries (Fin h) CC) with hf
    have hfm := subst_mem_subfieldCoeffSeries ha0 haK (coeff_coe_map_subtype_mem hD Q1)
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.coe_mul, MvPolynomial.coe_X, ← hf,
      MvPowerSeries.subst_mul (hasSubst_of_constantCoeff_eq_zero ha0), MvPowerSeries.subst_X (hasSubst_of_constantCoeff_eq_zero ha0), coeffDerivation_mul₂ hD hfm (haK j), h1]
    have ht : ∀ i, MvPowerSeries.subst a (MvPowerSeries.pderiv (R := CC) i (f * MvPowerSeries.X j)) =
        (if j = i then MvPowerSeries.subst a f else 0) + a j * MvPowerSeries.subst a (MvPowerSeries.pderiv (R := CC) i f) := by
      intro i
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.subst_add (hasSubst_of_constantCoeff_eq_zero ha0),
        MvPowerSeries.subst_mul (hasSubst_of_constantCoeff_eq_zero ha0), MvPowerSeries.subst_mul (hasSubst_of_constantCoeff_eq_zero ha0), MvPowerSeries.subst_X (hasSubst_of_constantCoeff_eq_zero ha0)]
      by_cases hji : j = i
      · subst hji
        rw [MvPowerSeries.pderiv_X_self, subst_one_of_constantCoeff_eq_zero ha0, if_pos rfl, mul_one]
      · rw [MvPowerSeries.pderiv_X_of_ne hji, subst_zero_of_constantCoeff_eq_zero₂ ha0, if_neg hji, mul_zero]
    simp only [ht, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]
    rfl

end
end AbsoluteGrothendieck.TransportRankOne.Der
