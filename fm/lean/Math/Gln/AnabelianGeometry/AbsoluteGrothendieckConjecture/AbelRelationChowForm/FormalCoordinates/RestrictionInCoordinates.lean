import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateLogarithms

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem map_flog' {h : ℕ} {CC : Type} [Field CC] [CharZero CC] (io : ℂ_[p] →+* CC) (u : padicComplexPowerSeries p h)
    (hu : constantCoeff u = 1) : map io (mvPowerSeriesLog u) = mvPowerSeriesLog (map io u) := by
  rw [mvPowerSeriesLog, PowerSeries.subst, map_subst, mvPowerSeriesLog, PowerSeries.subst]
  · congr 1
    · funext _; rw [map_sub, map_one]
    · exact PowerSeries.map_log io
  · exact hasSubst_of_constantCoeff_zero fun _ => by simp [hu]

theorem es_eq_mvPowerSeriesExp {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (y : CC) :
    es y = mvPowerSeriesExp (PowerSeries.C y * PowerSeries.X) := by
  rw [es, PowerSeries.rescale_eq_subst, mvPowerSeriesExp, smul_eq_C_mul]
  rfl

theorem onS_fromFormalCoordinates_eq_lineEval (hHT : openActionHodgeTateData p d e act c up) {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
    (io : ℂ_[p] →+* CC) (β : (Fin (d + 1 + e) → ℤ_[p]) → CC) (G : padicComplexPowerSeries p (d + 1 + e)) :
    onS io β (fromFormalCoordinates c up G) = lineEval io (coordinatePointOfBeta c up io β) G := by
  have hc : ∀ y : CC, constantCoeff (PowerSeries.C y * PowerSeries.X : PowerSeries CC) = 0 := fun y => by
    rw [map_mul]; exact mul_eq_zero_of_right _ PowerSeries.constantCoeff_X
  have hb : ∀ i : Fin (d + 1 + e), constantCoeff (es (β (Pi.single i 1)) - 1 : PowerSeries CC) = 0 := by
    intro i
    rw [es_eq_mvPowerSeriesExp, map_sub, constantCoeff_mvPowerSeriesExp (hc _), map_one, sub_self]
  have hbs := hasSubst_of_constantCoeff_zero hb
  have hY := Y_hasSubst (c := c) (up := up)
  rw [onS, fromFormalCoordinates, map_subst hY, subst_comp_subst_apply (hY.map io) hbs, lineEval]
  congr 1
  funext k
  have hlog : ∀ i, subst (fun i : Fin (d + 1 + e) => es (β (Pi.single i 1)) - 1) (map io (logOneAddX₂ p i)) =
      PowerSeries.C (β (Pi.single i 1)) * PowerSeries.X := by
    intro i
    rw [← mvPowerSeriesLog_one_add_X, map_flog' io _ (by simp), subst_mvPowerSeriesLog hb (by simp), map_add, map_one, map_X, subst_add hbs, subst_X hbs,
      ← coe_substAlgHom hbs, map_one, add_sub_cancel, es_eq_mvPowerSeriesExp, mvPowerSeriesLog_exp (hc _)]
  rw [formalCoordinate, invMatrixLogCoordinate, map_sum]
  have hm : ∀ i, map io (C (linearFormMatrixInv c up k i) * logOneAddX₂ p i) =
      C (io (linearFormMatrixInv c up k i)) * map io (logOneAddX₂ p i) := fun i => by rw [map_mul, map_C]
  rw [Finset.sum_congr rfl fun i _ => hm i, subst_sum_C_mul hb, Finset.sum_congr rfl fun i _ => by rw [hlog i],
    coordinatePointOfBeta, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]
  rfl

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
