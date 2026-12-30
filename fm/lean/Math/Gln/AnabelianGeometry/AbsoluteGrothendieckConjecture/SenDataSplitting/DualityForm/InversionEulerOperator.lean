import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Inversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.ChainRule

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

abbrev negBasisGroupElement (i : Fin h) : padicComplexPowerSeries p h := MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-Pi.single i 1))

theorem one_add_X_mul_negBasisGroupElement (i : Fin h) : (1 + X i) * negBasisGroupElement (p := p) i = 1 := by
  have e1 : (1 + X i : padicComplexPowerSeries p h) = MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (Pi.single i 1)) := by
    rw [(BinomialCharacter.binomialCharacterProperties_holds p h).2.2.1 i]; simp
  rw [e1, ← map_mul, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_add, add_neg_cancel, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1, map_one]

theorem g_pderiv (i k : Fin h) :
    pderiv (R := ℂ_[p]) k (negBasisGroupElement (p := p) i) = -(negBasisGroupElement (p := p) i) ^ 2 * pderiv (R := ℂ_[p]) k (1 + X i : padicComplexPowerSeries p h) := by
  have H := congrArg (pderiv (R := ℂ_[p]) k) (one_add_X_mul_negBasisGroupElement (p := p) i)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at H
  have e : pderiv (R := ℂ_[p]) k (negBasisGroupElement (p := p) i) =
      (negBasisGroupElement (p := p) i * (1 + X i)) * pderiv (R := ℂ_[p]) k (negBasisGroupElement (p := p) i) := by
    rw [mul_comm (negBasisGroupElement i), one_add_X_mul_negBasisGroupElement, one_mul]
  rw [e, mul_assoc, eq_neg_of_add_eq_zero_left H]
  ring

theorem pderiv_inversion (f : padicComplexPowerSeries p h) (k : Fin h) :
    pderiv (R := ℂ_[p]) k (groupInversionSubst p f) = -(groupInversionSubst p (pderiv (R := ℂ_[p]) k f)) * negBasisGroupElement (p := p) k ^ 2 := by
  unfold groupInversionSubst
  rw [AbsoluteGrothendieck.W71.Sn.pderiv_subst_chain_rule₂ hasSubst_inversion]
  rw [Finset.sum_eq_single k]
  · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, g_pderiv, map_add, Derivation.map_one_eq_zero,
      zero_add, pderiv_X_self]
    ring
  · intro i _ hik
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, g_pderiv, map_add, Derivation.map_one_eq_zero,
      zero_add, pderiv_X_of_ne hik, mul_zero, mul_zero]
  · simp

theorem invA_log (i : Fin h) : groupInversionSubst p (logOneAddX₂ p i) = -logOneAddX₂ p i := by
  refine eq_neg_of_add_eq_zero_left (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.eq_zero_of_pderiv ?_ fun k => ?_)
  · have h0 : constantCoeff (logOneAddX₂ p i) = 0 := by
      show logOneAddX₂ p i 0 = 0
      simp [logOneAddX₂]
    rw [map_add, h0, add_zero]
    unfold groupInversionSubst
    exact constantCoeff_subst_eq_zero hasSubst_inversion constantCoeff_th_neg_single_sub_one h0
  · rw [map_add, pderiv_inversion]
    have hd : pderiv (R := ℂ_[p]) i (logOneAddX₂ p i) = negBasisGroupElement (p := p) i := by
      have := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.one_add_X_mul_pderiv_log_self (p := p) i
      calc pderiv (R := ℂ_[p]) i (logOneAddX₂ p i) = (negBasisGroupElement i * (1 + X i)) * pderiv (R := ℂ_[p]) i (logOneAddX₂ p i) := by
            rw [mul_comm (negBasisGroupElement i), one_add_X_mul_negBasisGroupElement, one_mul]
        _ = negBasisGroupElement i := by rw [mul_assoc, this, mul_one]
    by_cases hki : k = i
    · subst hki
      rw [hd, inversion_map_zc_th, neg_neg, (BinomialCharacter.binomialCharacterProperties_holds p h).2.2.1 k]
      have := one_add_X_mul_negBasisGroupElement (p := p) k
      simp only [map_add, map_one, MvPowerSeries.map_X]
      linear_combination (-(negBasisGroupElement (p := p) k)) * this
    · rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.pderiv_log_one_add_X_of_ne i k hki, ← inversionHom_apply_eq_invA, map_zero]
      ring

variable {d e : ℕ}

theorem invA_eq_neg_of_logId {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : AbsoluteGrothendieck.SenSplittingMarkedGroup.openActionHodgeTateData p d e act c up)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (j : Fin (d + 1)) : groupInversionSubst p (t j) = -t j := by
  rw [AbsoluteGrothendieck.SenSplittingMarkedGroup.O.th_eq_logCoordinate_castAdd₂ hHT hL j, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.invMatrixLogCoordinate, ← inversionHom_apply_eq_invA, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, invA_C, invA_log, mul_neg]

theorem eulerOperator_comm_invA {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : AbsoluteGrothendieck.SenSplittingMarkedGroup.openActionHodgeTateData p d e act c up)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (f : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c t (groupInversionSubst p f) = groupInversionSubst p (senDerivation₂ p d e c t f) := by
  unfold senDerivation₂
  conv_rhs => rw [← inversionHom_apply_eq_invA, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL' : inversionRingHom (∑ j, C (c j (Pi.single i 1)) * t j) = -∑ j, C (c j (Pi.single i 1)) * t j := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, invA_C, invA_eq_neg_of_logId hHT hL, mul_neg]
  have h1 : inversionRingHom (1 + X i : padicComplexPowerSeries p (d + 1 + e)) = negBasisGroupElement (p := p) i := by
    rw [map_add, map_one, inversionHom_apply_eq_invA]
    unfold groupInversionSubst
    rw [subst_X hasSubst_inversion]
    ring
  rw [map_mul, map_mul, hL', h1, pderiv_inversion, inversionHom_apply_eq_invA]
  have := one_add_X_mul_negBasisGroupElement (p := p) (h := d + 1 + e) i
  linear_combination (-(∑ j, C (c j (Pi.single i 1)) * t j) * groupInversionSubst p (pderiv (R := ℂ_[p]) i f) * negBasisGroupElement (p := p) i) * this

end
end AbsoluteGrothendieck.W71.Du
