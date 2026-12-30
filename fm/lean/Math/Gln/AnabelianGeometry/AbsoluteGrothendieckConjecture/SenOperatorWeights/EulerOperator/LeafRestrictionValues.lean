import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.FormalExponential

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
variable (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)

include io in
theorem charZero_leafField : CharZero CC := charZero_of_injective_ringHom io.injective

theorem pderiv_onL (f : padicComplexPowerSeries p h) (k : Fin (m + 1)) : pderiv (R := CC) k (onL io β f) =
    ∑ l, onL io β (pderiv (R := ℂ_[p]) l f) * (C (β k (Pi.single l 1)) * ex fun i => β i (Pi.single l 1)) := by
  have := charZero_leafField io
  unfold onL
  rw [AbsoluteGrothendieck.W71.Sn.pderiv_subst_chain_rule₂ (onL_hs β)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mvPowerSeries_pderiv_map₃, map_sub, Derivation.map_one_eq_zero, sub_zero, pderiv_ex]

theorem onL_one_add_X (l : Fin h) :
    onL io β (1 + X l : padicComplexPowerSeries p h) = ex fun i => β i (Pi.single l 1) := by
  rw [onL_add, onL_one, onL_X]
  ring

theorem onL_log (j : Fin h) : onL io β (logOneAddX₂ p j) = ∑ i, C (β i (Pi.single j 1)) * X i := by
  have := charZero_leafField io
  refine eq_of_pderiv ?_ fun k => ?_
  · rw [onL_constantCoeff, AbsoluteGrothendieck.W71.Sn.constantCoeff_log_coordinate, map_zero, map_sum]
    simp
  · rw [pderiv_onL, pderiv_linearForm₂, Finset.sum_eq_single j (fun l _ hl => by
      rw [pderiv_log_one_add_X_of_ne j l hl, onL_zero, zero_mul]) (by simp)]
    have h1 := congrArg (onL io β) (one_add_X_mul_pderiv_log_self (p := p) j)
    rw [onL_mul, onL_one_add_X, onL_one] at h1
    linear_combination C (β k (Pi.single j 1)) * h1

theorem constantCoeff_groupElement (a : Fin h → ℤ_[p]) : constantCoeff (th p a) = 1 := by
  rw [th, map_prod, Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _]

theorem th_pderiv (a : Fin h → ℤ_[p]) (l : Fin h) :
    (1 + X l) * pderiv (R := ℂ_[p]) l (zA p (th p a)) = C (GaussFieldAbelConverse.zc p (a l)) * zA p (th p a) := by
  have h1 := congrArg (zA p) (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) a l)
  rw [map_mul, map_mul, map_add, map_one, map_X, map_C, ← mvPowerSeries_pderiv_map₃] at h1
  exact h1

theorem onL_th (hβ : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (a : Fin h → ℤ_[p]) :
    onL io β (zA p (th p a)) = ex fun i => β i a := by
  have := charZero_leafField io
  refine eq_expSeries_of_pderiv_eq _ ?_ fun k => ?_
  · rw [onL_constantCoeff, constantCoeff_map, constantCoeff_groupElement, map_one, map_one]
  · rw [pderiv_onL, hβ k a, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := congrArg (onL io β) (th_pderiv a l)
    rw [onL_mul, onL_mul, onL_one_add_X, onL_C] at h1
    rw [map_mul]
    linear_combination C (β k (Pi.single l 1)) * h1

theorem leafRestriction_sum_log (a : Fin h → ℂ_[p]) : onL io β (∑ j, C (a j) * logOneAddX₂ p j) =
    ∑ i, C (∑ j, io (a j) * β i (Pi.single j 1)) * X i := by
  simp only [onL_sum, onL_mul, onL_C, onL_log, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem leafRestriction_discEuler (N : Matrix (Fin h) (Fin h) ℂ_[p]) (w : Fin (m + 1) → ℤ)
    (hN : ∀ i l, ∑ j, io (N l j) * β i (Pi.single j 1) = (w i : CC) * β i (Pi.single l 1)) (f : padicComplexPowerSeries p h) :
    onL io β (LogarithmicVectorField p N f) = WeightedEulerOperator w (onL io β f) := by
  rw [euler_eq_sum_pderiv, LogarithmicVectorField, onL_sum]
  simp only [pderiv_onL, onL_mul, leafRestriction_sum_log, onL_one_add_X, hN]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  ring

variable {io} in
theorem tan_th (M : Dat p) {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ}
    (hT : M.Tan io β w) (a : Fin M.h → ℤ_[p]) : onL io β (zA p (th p a)) = ex fun i => β i a :=
  onL_th io β (fun i => (hT.2.2 i).2.1) a

variable {io} in
theorem leafRestriction_discEuler_of_tangent (M : Dat p) {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ}
    (hT : M.Tan io β w) (f : padicComplexPowerSeries p M.h) : onL io β (LogarithmicVectorField p M.N f) = WeightedEulerOperator w (onL io β f) :=
  leafRestriction_discEuler io β M.N w (fun i => (hT.2.2 i).2.2) f

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
