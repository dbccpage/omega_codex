import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateLogarithms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem constantCoeff_one_add_X_pow_sub_one {h : ℕ} {K : Type} [CommRing K] (i : Fin h) :
    constantCoeff ((1 + X i : MvPowerSeries (Fin h) K) ^ p - 1) = 0 := by simp

theorem frobeniusSubstCp_fromFormalCoordinates (_hHT : openActionHodgeTateData p d e act c up) (G : padicComplexPowerSeries p (d + 1 + e)) :
    frobeniusSubstCp (fromFormalCoordinates c up G) = fromFormalCoordinates c up (rescale (fun _ => (p : ℂ_[p])) G) := by
  have hY := hasSubst_of_constantCoeff_zero (constantCoeff_Y (c := c) (up := up))
  have hF := hasSubst_of_constantCoeff_zero (constantCoeff_one_add_X_pow_sub_one (p := p) (h := d + 1 + e) (K := ℂ_[p]))
  rw [frobeniusSubstCp, fromFormalCoordinates, fromFormalCoordinates, subst_comp_subst_apply hY hF, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X _) hY]
  congr 1
  funext k
  have h1 : ∀ i : Fin (d + 1 + e), subst (fun i => (1 + X i : padicComplexPowerSeries p (d + 1 + e)) ^ p - 1) (logOneAddX₂ p i) =
      C (p : ℂ_[p]) * logOneAddX₂ p i := fun i => by
    rw [← mvPowerSeriesLog_one_add_X, subst_mvPowerSeriesLog constantCoeff_one_add_X_pow_sub_one (by simp), ← coe_substAlgHom hF, map_add, map_one, substAlgHom_X,
      add_sub_cancel, mvPowerSeriesLog_one_add_X]
    refine mvPowerSeriesLog_eq_of_mul_pderiv (by simp) (by simp [constantCoeff_coordinateLog]) fun m => ?_
    rw [pderiv_pow, ← one_add_X_mul_pderiv_coordinateLog, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_natCast]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    have : (1 + X i : padicComplexPowerSeries p (d + 1 + e)) ^ p = (1 + X i) ^ (p - 1) * (1 + X i) := by
      rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  rw [Pi.smul_apply', subst_smul hY, subst_X hY, formalCoordinate, invMatrixLogCoordinate, subst_sum_C_mul constantCoeff_one_add_X_pow_sub_one, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h1, smul_eq_C_mul]; ring

theorem mvPowerSeriesLog_frC {h : ℕ} (f : padicComplexPowerSeries p h) (hf : constantCoeff f = 1) :
    mvPowerSeriesLog (frobeniusSubstCp f) = frobeniusSubstCp (mvPowerSeriesLog f) := (subst_mvPowerSeriesLog constantCoeff_one_add_X_pow_sub_one hf).symm

theorem map_flog_eq_mvPowerSeriesLog_map {h : ℕ} (f : MvPowerSeries (Fin h) ℚ_[p]) (hf : constantCoeff f = 1) :
    MvPowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) (AbsoluteGrothendieck.ConfigurationProductFibres.formalLogarithm p f) =
      mvPowerSeriesLog (MvPowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) f) := by
  rw [AbsoluteGrothendieck.ConfigurationProductFibres.formalLogarithm, PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hf])), mvPowerSeriesLog,
    map_sub, map_one]
  congr 1
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_log]
  split_ifs <;> simp

theorem map_frobenius_eq_frobeniusSubstCp_map {h : ℕ} (f : MvPowerSeries (Fin h) ℚ_[p]) :
    MvPowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) (AbsoluteGrothendieck.ConfigurationProductFibres.frob p f) =
      frobeniusSubstCp (MvPowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) f) := by
  rw [AbsoluteGrothendieck.ConfigurationProductFibres.frob, map_subst (hasSubst_of_constantCoeff_zero constantCoeff_one_add_X_pow_sub_one), frobeniusSubstCp]
  simp only [map_sub, map_pow, map_add, map_one, map_X]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
