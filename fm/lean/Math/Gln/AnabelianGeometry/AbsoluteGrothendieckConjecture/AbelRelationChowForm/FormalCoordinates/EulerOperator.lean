import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateLogarithms

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem D_Psi (g : Fin (d + 1 + e) → padicComplexPowerSeries p (d + 1 + e)) (G : padicComplexPowerSeries p (d + 1 + e)) :
    ∑ i, g i * pderiv (R := ℂ_[p]) i (fromFormalCoordinates c up G) =
      ∑ k, fromFormalCoordinates c up (pderiv (R := ℂ_[p]) k G) * ∑ i, g i * pderiv (R := ℂ_[p]) i (formalCoordinate c up k) :=
  sum_mul_pderiv_subst_chain_rule constantCoeff_formalCoordinate g G

theorem fromFormalCoordinates_X (k : Fin (d + 1 + e)) : fromFormalCoordinates c up (X k) = formalCoordinate c up k := subst_X Y_hasSubst k

theorem fromFormalCoordinates_eq_substAlgHom (G : padicComplexPowerSeries p (d + 1 + e)) :
    fromFormalCoordinates c up G = substAlgHom (Y_hasSubst (c := c) (up := up)) G :=
  (congrFun (coe_substAlgHom (Y_hasSubst (c := c) (up := up))) G).symm

theorem pderiv_C_mul_padicComplex {h : ℕ} (i : Fin h) (a : ℂ_[p]) (f : padicComplexPowerSeries p h) :
    pderiv (R := ℂ_[p]) i (C a * f) = C a * pderiv (R := ℂ_[p]) i f := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]

theorem E_fromFormalCoordinates_eq_partialEuler (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (G : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (fromFormalCoordinates c up G) = fromFormalCoordinates c up (partialEulerOperator₂ G) := by
  have h1 := D_Psi (c := c) (up := up) (fun i => (1 + X i) * ∑ j, C (c j (Pi.single i 1)) * th j) G
  have hE : ∀ f, senDerivation₂ p d e c th f = ∑ i, ((1 + X i) * ∑ j, C (c j (Pi.single i 1)) * th j) * pderiv (R := ℂ_[p]) i f :=
    fun f => rfl
  rw [hE, h1]
  simp_rw [← hE, formalCoordinate, derivation_E_logCoordinate_eq_sum hHT hL, Finset.mul_sum]
  rw [Finset.sum_comm, partialEulerOperator₂, fromFormalCoordinates_eq_substAlgHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (Fin.castAdd e j)]
  · rw [Matrix.one_apply_eq, map_one, one_mul, map_mul, ← fromFormalCoordinates_eq_substAlgHom, ← fromFormalCoordinates_eq_substAlgHom, fromFormalCoordinates_X, formalCoordinate,
      mul_comm]
  · intro b _ hb
    rw [Matrix.one_apply_ne hb, map_zero, zero_mul, mul_zero]
  · simp

theorem vt_Psi_eq_Psi_pderiv (hHT : openActionHodgeTateData p d e act c up) (k : Fin (d + 1 + e)) (G : padicComplexPowerSeries p (d + 1 + e)) :
    formalCoordinateDerivative c up k (fromFormalCoordinates c up G) = fromFormalCoordinates c up (pderiv (R := ℂ_[p]) k G) := by
  have hv : ∀ f, formalCoordinateDerivative c up k f = ∑ i, (C (linearFormMatrix c up i k) * (1 + X i)) * pderiv (R := ℂ_[p]) i f :=
    fun f => by simp only [formalCoordinateDerivative, mul_assoc]
  have hY : ∀ m, formalCoordinateDerivative c up k (formalCoordinate c up m) = C ((1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]) m k) := by
    intro m
    rw [formalCoordinateDerivative, ← linearFormMatrixInv_mul_linearFormMatrix hHT, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : pderiv (R := ℂ_[p]) i (formalCoordinate c up m) = C (linearFormMatrixInv c up m i) * pderiv (R := ℂ_[p]) i (logOneAddX₂ p i) := by
      rw [formalCoordinate, invMatrixLogCoordinate, map_sum, Finset.sum_eq_single i]
      · rw [pderiv_C_mul_padicComplex]
      · intro b _ hb
        rw [pderiv_C_mul_padicComplex, pderiv_log_one_add_X_of_ne b i (Ne.symm hb), mul_zero]
      · simp
    rw [hp, map_mul]
    have h3 := one_add_X_mul_pderiv_log_self (p := p) i
    linear_combination (C (linearFormMatrix c up i k) * C (linearFormMatrixInv c up m i)) * h3
  rw [hv, D_Psi]
  simp_rw [← hv, hY]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.one_apply_eq, map_one, mul_one]
  · intro b _ hb
    rw [Matrix.one_apply_ne hb, map_zero, mul_zero]
  · simp

theorem mul_E_mvPowerSeriesLog (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (f : padicComplexPowerSeries p (d + 1 + e))
    (hf : constantCoeff f = 1) : f * senDerivation₂ p d e c th (mvPowerSeriesLog f) = senDerivation₂ p d e c th f := by
  have hE : ∀ g, senDerivation₂ p d e c th g =
      ∑ i, ((1 + X i) * ∑ j, C (c j (Pi.single i 1)) * th j) * pderiv (R := ℂ_[p]) i g := fun _ => rfl
  rw [hE, hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_dlog_mvPowerSeries hf]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
