import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixCoercion

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

variable {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem continuous_appendedLinearForms (hHT : openActionHodgeTateData p d e act c up) (k : Fin (d + 1 + e)) :
    Continuous (appendedLinearForms c up k) := by
  induction k using Fin.addCases with
  | left j => simpa [appendedLinearForms] using hHT.2.2.1 j
  | right l => simpa [appendedLinearForms] using hHT.2.2.2.1 l

theorem isUnit_det_linearFormMatrix (hHT : openActionHodgeTateData p d e act c up) : IsUnit (linearFormMatrix c up).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  apply hv0
  have hall : ∀ a, ∑ k, v k * appendedLinearForms c up k a = 0 := by
    intro a
    simp_rw [fun k => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (appendedLinearForms c up k) (continuous_appendedLinearForms hHT k) a,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, linearFormMatrix, Pi.zero_apply] at this
    calc ∑ k, v k * (algebraMap ℚ_[p] ℂ_[p] (a i) * appendedLinearForms c up k (Pi.single i 1))
        = algebraMap ℚ_[p] ℂ_[p] (a i) * ∑ k, appendedLinearForms c up k (Pi.single i 1) * v k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  have hsplit : ∀ a, ∑ j, v (Fin.castAdd e j) * c j a + ∑ l, v (Fin.natAdd (d + 1) l) * up l a = 0 := by
    intro a
    have := hall a
    rw [Fin.sum_univ_add] at this
    simpa [appendedLinearForms] using this
  obtain ⟨h0, hu⟩ := hHT.2.2.2.2.2.2.2 _ _ hsplit
  funext k
  induction k using Fin.addCases with
  | left j => exact congrFun h0 j
  | right l => exact congrFun hu l

theorem linearFormMatrixInv_mul_linearFormMatrix (hHT : openActionHodgeTateData p d e act c up) : linearFormMatrixInv c up * linearFormMatrix c up = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_linearFormMatrix hHT)

theorem linearFormMatrix_mul_linearFormMatrixInv (hHT : openActionHodgeTateData p d e act c up) : linearFormMatrix c up * linearFormMatrixInv c up = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_linearFormMatrix hHT)

theorem logCoordinate_logarithmIdentity (hHT : openActionHodgeTateData p d e act c up) :
    isLogHodgeTateDecomposition p d e c up (fun j => invMatrixLogCoordinate c up (Fin.castAdd e j))
      (fun l => invMatrixLogCoordinate c up (Fin.natAdd (d + 1) l)) := by
  rw [logIdentity_iff_linearFormMatrix, Fin.append_castAdd_natAdd]
  intro i
  simp only [invMatrixLogCoordinate]
  rw [sum_C_mul_sum_C_mul, linearFormMatrix_mul_linearFormMatrixInv hHT, sum_C_one_mul]

theorem append_eq_logCoordinate_of_logarithmIdentity (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (k : Fin (d + 1 + e)) :
    Fin.append th u k = invMatrixLogCoordinate c up k := by
  rw [logIdentity_iff_linearFormMatrix] at hL
  simp only [invMatrixLogCoordinate]
  simp_rw [hL]
  rw [sum_C_mul_sum_C_mul, linearFormMatrixInv_mul_linearFormMatrix hHT, sum_C_one_mul]

theorem th_eq_logCoordinate_castAdd₂ (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (j : Fin (d + 1)) :
    th j = invMatrixLogCoordinate c up (Fin.castAdd e j) := by
  rw [← append_eq_logCoordinate_of_logarithmIdentity hHT hL, Fin.append_left]

theorem u_eq_logCoordinate_natAdd₂ (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (l : Fin e) :
    u l = invMatrixLogCoordinate c up (Fin.natAdd (d + 1) l) := by
  rw [← append_eq_logCoordinate_of_logarithmIdentity hHT hL, Fin.append_right]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
