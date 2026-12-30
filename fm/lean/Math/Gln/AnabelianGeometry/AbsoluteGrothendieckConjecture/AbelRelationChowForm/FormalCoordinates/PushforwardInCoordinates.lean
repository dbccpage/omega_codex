import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateLogarithms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Duality

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem constantCoeff_grp_sub_one {h : ℕ} (x : Fin h → ℤ_[p]) : constantCoeff (AbsoluteGrothendieck.DeterminantFactorization.grp p x - 1) = 0 := by
  simp [AbsoluteGrothendieck.DeterminantFactorization.grp, map_prod, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one]

theorem map_grp_eq_exp_sum_log {h : ℕ} (x : Fin h → ℤ_[p]) : MvPowerSeries.map (rankOneBaseCp p).ι (AbsoluteGrothendieck.DeterminantFactorization.grp p x) =
    mvPowerSeriesExp (∑ i, C ((rankOneBaseCp p).ι (x i)) * logOneAddX₂ p i) := by
  have hc := constantCoeff_grp_sub_one x
  rw [map_sub, map_one, sub_eq_zero] at hc
  refine (mvPowerSeriesExp_eq_of_mul_pderiv (by rw [constantCoeff_map, hc, map_one]) (by simp [constantCoeff_coordinateLog]) fun m => ?_).symm
  have h1 := congrArg (MvPowerSeries.map (rankOneBaseCp p).ι) (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) x m)
  rw [map_mul, map_mul, map_add, map_one, map_X, map_C, ← pderiv_map_padicInt_series] at h1
  have h0 : (1 + X m : padicComplexPowerSeries p h) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
  refine mul_left_cancel₀ h0 (Eq.trans ?_ h1.symm)
  rw [map_sum, Finset.sum_eq_single m (fun i _ hi => by
    rw [Derivation.leibniz, pderiv_C, pderiv_log_one_add_X_of_ne i m (Ne.symm hi)]; simp) (by simp),
    Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  have h2 := one_add_X_mul_pderiv_log_self (p := p) m
  rw [AbsoluteGrothendieck.DeterminantFactorization.grp]
  linear_combination (C ((rankOneBaseCp p).ι (x m)) * MvPowerSeries.map (rankOneBaseCp p).ι (∏ j, onePlusXPadicPow p j (x j))) * h2

theorem constantCoeff_exp_X_sub_one : constantCoeff (mvPowerSeriesExp (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - 1) = 0 := by
  rw [map_sub, constantCoeff_mvPowerSeriesExp (by simp), map_one, sub_self]

theorem comp_hat {h : ℕ} (ν : padicIntMvPowerSeries p 1) {L : padicComplexPowerSeries p h} (hL : constantCoeff L = 0) :
    oneVarSubst (substExpSubOne₂ ν) L = subst (fun _ : Fin 1 => mvPowerSeriesExp L - 1) (MvPowerSeries.map (rankOneBaseCp p).ι ν) := by
  have hs := hasSubst_of_constantCoeff_zero (a := fun _ : Fin 1 => L) fun _ => hL
  rw [oneVarSubst, substExpSubOne₂, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_exp_X_sub_one) hs]
  congr 1
  funext i
  rw [← coe_substAlgHom hs, map_sub, map_one, coe_substAlgHom, subst_mvPowerSeriesExp (fun _ => hL) (by simp), subst_X hs]

theorem map_push_eq_fromFormalCoordinates (hHT : openActionHodgeTateData p d e act c up) (x : Fin (d + 1 + e) → ℤ_[p]) (ν : padicIntMvPowerSeries p 1) :
    MvPowerSeries.map (rankOneBaseCp p).ι (AbsoluteGrothendieck.DeterminantFactorization.push p ![x] ν) = fromFormalCoordinates c up (oneVarSubst (substExpSubOne₂ ν) (linearFormInCoordinates c up x)) := by
  have hY := hasSubst_of_constantCoeff_zero (constantCoeff_Y (c := c) (up := up))
  have hL : constantCoeff (linearFormInCoordinates c up x) = 0 := by simp [linearFormInCoordinates]
  rw [comp_hat ν hL, fromFormalCoordinates, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => by
    rw [map_sub, constantCoeff_mvPowerSeriesExp hL, map_one, sub_self]) hY, AbsoluteGrothendieck.DeterminantFactorization.push,
    map_subst (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_grp_sub_one _)]
  congr 1
  funext i
  rw [← coe_substAlgHom hY, map_sub, map_sub, map_one, map_one, coe_substAlgHom, subst_mvPowerSeriesExp constantCoeff_Y hL, map_grp_eq_exp_sum_log,
    linearFormInCoordinates, subst_sum_C_mul constantCoeff_Y, Subsingleton.elim i 0]
  congr 2
  simp only [subst_X hY, ← sum_linearFormMatrix_mul_Y_eq_log hHT, Finset.mul_sum, Matrix.cons_val_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Tp.continuous_addHom_toV_eq_sum _ (continuous_appendedLinearForms hHT k), map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, GaussFieldAbelConverse.Ch.rankOneBaseCp_iota, mul_assoc]; rfl

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
