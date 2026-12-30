import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateLogarithms

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem constantCoeff_logInFormalCoordinates (i : Fin (d + 1 + e)) : constantCoeff (logInFormalCoordinates c up i) = 0 := by simp [logInFormalCoordinates]

theorem constantCoeff_exp_L_sub_one (i : Fin (d + 1 + e)) : constantCoeff (mvPowerSeriesExp (logInFormalCoordinates c up i) - 1) = 0 := by
  rw [map_sub, constantCoeff_mvPowerSeriesExp (constantCoeff_logInFormalCoordinates i), map_one, sub_self]

theorem Psi_Phi (hHT : openActionHodgeTateData p d e act c up) (f : padicComplexPowerSeries p (d + 1 + e)) :
    fromFormalCoordinates c up (toFormalCoordinates c up f) = f := by
  have hY := hasSubst_of_constantCoeff_zero (constantCoeff_Y (c := c) (up := up))
  rw [fromFormalCoordinates, toFormalCoordinates, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_exp_L_sub_one) hY]
  have : (fun i => subst (formalCoordinate c up) (mvPowerSeriesExp (logInFormalCoordinates c up i) - 1)) = X := funext fun i => by
    rw [← coe_substAlgHom hY, map_sub, map_one, coe_substAlgHom, subst_mvPowerSeriesExp constantCoeff_Y (constantCoeff_logInFormalCoordinates i), logInFormalCoordinates,
      subst_sum_C_mul constantCoeff_Y]
    simp only [subst_X hY]
    rw [sum_linearFormMatrix_mul_Y_eq_log hHT, mvPowerSeriesExp_eq_of_mul_pderiv (u := 1 + X i) (by simp) (constantCoeff_coordinateLog i) (one_add_X_mul_pderiv_coordinateLog i), add_sub_cancel_left]
  rw [this, subst_self, id]

theorem Phi_Psi (hHT : openActionHodgeTateData p d e act c up) (G : padicComplexPowerSeries p (d + 1 + e)) :
    toFormalCoordinates c up (fromFormalCoordinates c up G) = G := by
  have hE := hasSubst_of_constantCoeff_zero (constantCoeff_exp_L_sub_one (c := c) (up := up))
  rw [fromFormalCoordinates, toFormalCoordinates, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_Y) hE]
  have h1 : ∀ i, subst (fun i => mvPowerSeriesExp (logInFormalCoordinates c up i) - 1) (logOneAddX₂ p i) = logInFormalCoordinates c up i := fun i => by
    rw [← mvPowerSeriesLog_one_add_X, subst_mvPowerSeriesLog constantCoeff_exp_L_sub_one (by simp), ← coe_substAlgHom hE, map_add, map_one, substAlgHom_X,
      add_sub_cancel, mvPowerSeriesLog_exp (constantCoeff_logInFormalCoordinates i)]
  have : (fun k => subst (fun i => mvPowerSeriesExp (logInFormalCoordinates c up i) - 1) (formalCoordinate c up k)) = X := funext fun k => by
    rw [formalCoordinate, invMatrixLogCoordinate, subst_sum_C_mul constantCoeff_exp_L_sub_one]
    simp only [h1]
    simp only [logInFormalCoordinates]
    rw [sum_C_mul_sum_C_mul, linearFormMatrixInv_mul_linearFormMatrix hHT, sum_C_one_mul]
  rw [this, subst_self, id]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
