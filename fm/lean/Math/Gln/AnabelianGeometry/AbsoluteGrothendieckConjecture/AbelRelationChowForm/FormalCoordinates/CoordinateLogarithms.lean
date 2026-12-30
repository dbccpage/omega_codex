import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.Defs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
section
variable {σ τ K : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Field K] [CharZero K]

theorem pderiv_powerSeries_subst {φ : MvPowerSeries τ K} (hφ : constantCoeff φ = 0) (g : PowerSeries K) (i : τ) :
    pderiv (R := K) i (PowerSeries.subst φ g) = PowerSeries.subst φ (PowerSeries.derivative (R := K) g) * pderiv (R := K) i φ := by
  have := pderiv_subst_chain_rule₃ (a := fun _ : Unit => φ) (fun _ => hφ) i g
  rw [Fintype.sum_unique] at this
  exact this

omit [DecidableEq σ] [DecidableEq τ] [CharZero K] [Fintype τ] in
theorem subst_powerSeries_subst {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0) {φ : MvPowerSeries σ K}
    (hφ : constantCoeff φ = 0) (g : PowerSeries K) :
    subst a (PowerSeries.subst φ g) = PowerSeries.subst (subst a φ) g :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hφ).const (hasSubst_of_constantCoeff_zero ha) g

omit [DecidableEq σ] [DecidableEq τ] [CharZero K] [Fintype τ] in
theorem constantCoeff_subst_eq_constantCoeff {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ K) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have h1 := constantCoeff_subst_eq_zero hs ha (f := f - C (constantCoeff f)) (by simp)
  rw [subst_sub hs, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h1
  exact h1

omit [DecidableEq τ] [Fintype τ] in
theorem constantCoeff_mvPowerSeriesExp {φ : MvPowerSeries τ K} (hφ : constantCoeff φ = 0) : constantCoeff (mvPowerSeriesExp φ) = 1 :=
  (constantCoeff_subst_eq_constantCoeff (a := fun _ : Unit => φ) (fun _ => hφ) (PowerSeries.exp K)).trans PowerSeries.constantCoeff_exp

omit [DecidableEq τ] [Fintype τ] in
theorem constantCoeff_mvPowerSeriesLog {u : MvPowerSeries τ K} (hu : constantCoeff u = 1) : constantCoeff (mvPowerSeriesLog u) = 0 :=
  (constantCoeff_subst_eq_constantCoeff (a := fun _ : Unit => u - 1) (fun _ => by simp [hu]) (PowerSeries.log K)).trans
    PowerSeries.constantCoeff_log

theorem pderiv_mvPowerSeriesExp {φ : MvPowerSeries τ K} (hφ : constantCoeff φ = 0) (i : τ) :
    pderiv (R := K) i (mvPowerSeriesExp φ) = mvPowerSeriesExp φ * pderiv (R := K) i φ := by
  rw [mvPowerSeriesExp, pderiv_powerSeries_subst hφ, PowerSeries.derivative_exp]

theorem one_add_X_mul_derivative_log : (1 + PowerSeries.X) * PowerSeries.derivative (R := K) (PowerSeries.log K) = 1 := by
  rw [PowerSeries.deriv_log]
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simp [pow_succ]

theorem mul_dlog_mvPowerSeries {u : MvPowerSeries τ K} (hu : constantCoeff u = 1) (i : τ) :
    u * pderiv (R := K) i (mvPowerSeriesLog u) = pderiv (R := K) i u := by
  have h0 : constantCoeff (u - 1) = 0 := by simp [hu]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero h0
  have h1 := congrArg (PowerSeries.substAlgHom (R := K) hs) (one_add_X_mul_derivative_log (K := K))
  rw [map_mul, map_add, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom, add_sub_cancel] at h1
  rw [mvPowerSeriesLog, pderiv_powerSeries_subst h0, ← mul_assoc, h1, one_mul, map_sub, pderiv_one, sub_zero]

theorem mvPowerSeriesLog_eq_of_mul_pderiv {u φ : MvPowerSeries τ K} (hu : constantCoeff u = 1) (hφ : constantCoeff φ = 0)
    (h : ∀ i, u * pderiv (R := K) i φ = pderiv (R := K) i u) : mvPowerSeriesLog u = φ := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  exact pderiv.ext (fun i => mul_left_cancel₀ h0 ((mul_dlog_mvPowerSeries hu i).trans (h i).symm))
    ((constantCoeff_mvPowerSeriesLog hu).trans hφ.symm)

theorem mvPowerSeriesLog_exp {φ : MvPowerSeries τ K} (hφ : constantCoeff φ = 0) : mvPowerSeriesLog (mvPowerSeriesExp φ) = φ :=
  mvPowerSeriesLog_eq_of_mul_pderiv (constantCoeff_mvPowerSeriesExp hφ) hφ fun i => (pderiv_mvPowerSeriesExp hφ i).symm

theorem mvPowerSeriesExp_eq_of_mul_pderiv {u φ : MvPowerSeries τ K} (hu : constantCoeff u = 1) (hφ : constantCoeff φ = 0)
    (h : ∀ i, u * pderiv (R := K) i φ = pderiv (R := K) i u) : mvPowerSeriesExp φ = u := by
  have h1 : u * u⁻¹ = 1 := MvPowerSeries.mul_inv_cancel u (by simp [hu])
  have h2 : mvPowerSeriesExp φ * u⁻¹ = 1 := by
    refine pderiv.ext (fun i => ?_) (by simp [constantCoeff_mvPowerSeriesExp hφ, hu])
    have h3 := congrArg (pderiv (R := K) i) h1
    rw [Derivation.leibniz, ← h i, pderiv_one] at h3
    rw [Derivation.leibniz, pderiv_mvPowerSeriesExp hφ, pderiv_one]
    simp only [smul_eq_mul] at h3 ⊢
    linear_combination mvPowerSeriesExp φ * u⁻¹ * h3 -
      (mvPowerSeriesExp φ * pderiv (R := K) i u⁻¹ + mvPowerSeriesExp φ * u⁻¹ * pderiv (R := K) i φ) * h1
  linear_combination u * h2 - mvPowerSeriesExp φ * h1

omit [DecidableEq σ] [DecidableEq τ] [Fintype τ] in
theorem subst_mvPowerSeriesExp {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0) {φ : MvPowerSeries σ K}
    (hφ : constantCoeff φ = 0) : subst a (mvPowerSeriesExp φ) = mvPowerSeriesExp (subst a φ) := subst_powerSeries_subst ha hφ _

omit [DecidableEq σ] [DecidableEq τ] [Fintype τ] in
theorem subst_mvPowerSeriesLog {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0) {u : MvPowerSeries σ K}
    (hu : constantCoeff u = 1) : subst a (mvPowerSeriesLog u) = mvPowerSeriesLog (subst a u) := by
  have hs := hasSubst_of_constantCoeff_zero ha
  rw [mvPowerSeriesLog, subst_powerSeries_subst ha (by simp [hu]), mvPowerSeriesLog, ← coe_substAlgHom hs, map_sub, map_one]

omit [DecidableEq σ] [DecidableEq τ] [Fintype τ] [CharZero K] in
theorem subst_sum_C_mul {ι : Type} [Fintype ι] {a : σ → MvPowerSeries τ K} (ha : ∀ s, constantCoeff (a s) = 0)
    (m : ι → K) (f : ι → MvPowerSeries σ K) : subst a (∑ k, C (m k) * f k) = ∑ k, C (m k) * subst a (f k) := by
  have hs := hasSubst_of_constantCoeff_zero ha
  rw [← coe_substAlgHom hs, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, coe_substAlgHom, subst_C]
end
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem constantCoeff_coordinateLog {h : ℕ} (i : Fin h) : constantCoeff (logOneAddX₂ p i) = 0 := by
  change logOneAddX₂ p i 0 = 0
  simp [logOneAddX₂]

theorem one_add_X_mul_pderiv_coordinateLog {h : ℕ} (i m : Fin h) :
    (1 + X i) * pderiv (R := ℂ_[p]) m (logOneAddX₂ p i) = pderiv (R := ℂ_[p]) m (1 + X i : padicComplexPowerSeries p h) := by
  rw [map_add, pderiv_one, zero_add]
  by_cases hm : m = i
  · rw [hm, one_add_X_mul_pderiv_log_self, pderiv_X_self]
  · rw [pderiv_log_one_add_X_of_ne i m hm, mul_zero, pderiv_X_of_ne (Ne.symm hm)]

theorem mvPowerSeriesLog_one_add_X {h : ℕ} (i : Fin h) : mvPowerSeriesLog (1 + X i : padicComplexPowerSeries p h) = logOneAddX₂ p i :=
  mvPowerSeriesLog_eq_of_mul_pderiv (by simp) (constantCoeff_coordinateLog i) (one_add_X_mul_pderiv_coordinateLog i)

theorem constantCoeff_Y (k : Fin (d + 1 + e)) : constantCoeff (formalCoordinate c up k) = 0 := by
  simp [formalCoordinate, invMatrixLogCoordinate, constantCoeff_coordinateLog]

theorem sum_linearFormMatrix_mul_Y_eq_log (hHT : openActionHodgeTateData p d e act c up) (i : Fin (d + 1 + e)) :
    ∑ k, C (linearFormMatrix c up i k) * formalCoordinate c up k = logOneAddX₂ p i := by
  simp only [formalCoordinate, invMatrixLogCoordinate]
  rw [sum_C_mul_sum_C_mul, linearFormMatrix_mul_linearFormMatrixInv hHT, sum_C_one_mul]
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
