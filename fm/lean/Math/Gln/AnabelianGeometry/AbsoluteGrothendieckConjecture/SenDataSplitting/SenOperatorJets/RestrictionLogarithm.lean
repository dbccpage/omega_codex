import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionRingMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

theorem toV_single_one₂ (i : Fin h) : toV p (Pi.single i (1 : ℤ_[p])) = Pi.single i 1 := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [toV]
  · simp [toV, hk]

theorem pderiv_mvPowerSeries_map (io : ℂ_[p] →+* CC) (i : Fin h) (f : padicComplexPowerSeries p h) :
    pderiv (R := CC) i (MvPowerSeries.map io f) = MvPowerSeries.map io (pderiv (R := ℂ_[p]) i f) := by
  ext n
  simp [coeff_pderiv, MvPowerSeries.coeff_map, map_mul, map_add, map_natCast]

theorem onS_deriv (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    PowerSeries.derivative (R := CC) (onS io β f) =
      ∑ i, onS io β (pderiv (R := ℂ_[p]) i f) * (PowerSeries.C (β (Pi.single i 1)) * es (β (Pi.single i 1))) := by
  unfold onS
  rw [deriv_subst (hasSubst_es_single_sub_one β)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mvPowerSeries_map, map_sub, Derivation.map_one_eq_zero, sub_zero, chainRule_derivative_es]

theorem onS_const (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    PowerSeries.constantCoeff (onS io β f) = io (MvPowerSeries.constantCoeff f) := by
  have hf : f = C (MvPowerSeries.constantCoeff f) + (f - C (MvPowerSeries.constantCoeff f)) := by ring
  have h0 : PowerSeries.constantCoeff (onS io β (f - C (MvPowerSeries.constantCoeff f))) = 0 := by
    unfold onS
    refine constantCoeff_subst_eq_zero (hasSubst_es_single_sub_one β) (fun i => constantCoeff_es_sub_one _) ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, MvPowerSeries.constantCoeff_C, sub_self,
      map_zero]
  conv_lhs => rw [hf]
  rw [onS_add, map_add, h0, add_zero, onS_C, PowerSeries.constantCoeff_C]

theorem onS_zero (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : onS io β (0 : padicComplexPowerSeries p h) = 0 := by
  rw [← restrictionToSigmaHom_apply, map_zero]

theorem onS_log (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) :
    onS io β (logOneAddX₂ p i) = PowerSeries.C (β (Pi.single i 1)) * PowerSeries.X := by
  apply PowerSeries.derivative.ext
  · rw [onS_deriv, Finset.sum_eq_single i (fun m _ hm => by
      rw [pderiv_log_one_add_X_of_ne i m hm, onS_zero, zero_mul]) (by simp)]
    have h1 : onS io β (pderiv (R := ℂ_[p]) i (logOneAddX₂ p i)) * es (β (Pi.single i 1)) = 1 := by
      have := congrArg (onS io β) (one_add_X_mul_pderiv_log_self (p := p) i)
      rw [onS_mul₂, onS_add, onS_one, onS_X] at this
      rw [← this]; ring
    rw [Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, mul_one]
    calc onS io β (pderiv (R := ℂ_[p]) i (logOneAddX₂ p i)) * (PowerSeries.C (β (Pi.single i 1)) * es (β (Pi.single i 1)))
        = PowerSeries.C (β (Pi.single i 1)) * (onS io β (pderiv (R := ℂ_[p]) i (logOneAddX₂ p i)) *
            es (β (Pi.single i 1))) := by ring
      _ = PowerSeries.C (β (Pi.single i 1)) := by rw [h1, mul_one]
  · rw [onS_const, map_mul, PowerSeries.constantCoeff_X, mul_zero]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change io (logOneAddX₂ p i 0) = 0
    simp [logOneAddX₂]

end
end AbsoluteGrothendieck.W71.Sn
