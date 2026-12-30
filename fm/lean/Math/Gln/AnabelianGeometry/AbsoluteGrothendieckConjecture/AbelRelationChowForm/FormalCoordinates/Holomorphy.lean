import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.EvaluationRingHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.InverseCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.RestrictionInCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.FrobeniusDifference
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficients

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem pos_and_lt_one_of_mem_admissibleNormRadii₂ {r : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p) : 0 < r ∧ r < 1 :=
  ⟨lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1, hr.2.1⟩

theorem tate_vt_of_tate (k : Fin (d + 1 + e)) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : memAllTateAlgebras f) : memAllTateAlgebras (formalCoordinateDerivative c up k f) :=
  fun r hr => sum_mem fun i _ => mul_mem (isRestricted_C _ _) (mul_mem (one_add_X_mem_tateAlgebra r i)
    (AbsoluteGrothendieck.GaussPointSenTheory.J.a_pderiv_mem (pos_and_lt_one_of_mem_admissibleNormRadii₂ hr).1 (hf r hr) i))

variable (c up) in
def allTateCoordinateSubring : Subring (padicComplexPowerSeries p (d + 1 + e)) :=
  (⨅ r ∈ admissibleNormRadii ℂ_[p] p, tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r).comap
    (substAlgHom (R := ℂ_[p]) (Y_hasSubst (c := c) (up := up))).toRingHom

theorem PT_iff {G : padicComplexPowerSeries p (d + 1 + e)} : G ∈ allTateCoordinateSubring c up ↔ memAllTateAlgebras (fromFormalCoordinates c up G) := by
  rw [allTateCoordinateSubring, Subring.mem_comap, fromFormalCoordinates_eq_substAlgHom]
  simp only [Subring.mem_iInf]
  rfl

theorem PT_Phi (hHT : openActionHodgeTateData p d e act c up) {f : padicComplexPowerSeries p (d + 1 + e)} (hf : memAllTateAlgebras f) :
    toFormalCoordinates c up f ∈ allTateCoordinateSubring c up := by
  rwa [PT_iff, Psi_Phi hHT]

theorem PT_der (hHT : openActionHodgeTateData p d e act c up) (k : Fin (d + 1 + e)) {G : padicComplexPowerSeries p (d + 1 + e)}
    (hG : G ∈ allTateCoordinateSubring c up) : pderiv (R := ℂ_[p]) k G ∈ allTateCoordinateSubring c up := by
  rw [PT_iff] at hG ⊢
  rw [← vt_Psi_eq_Psi_pderiv hHT]
  exact tate_vt_of_tate k hG

theorem PT_C (a : ℂ_[p]) : (C a : padicComplexPowerSeries p (d + 1 + e)) ∈ allTateCoordinateSubring c up := by
  rw [PT_iff, fromFormalCoordinates, subst_C]
  exact fun r _ => isRestricted_C _ _

theorem PT_X (k : Fin (d + 1 + e)) : (X k : padicComplexPowerSeries p (d + 1 + e)) ∈ allTateCoordinateSubring c up := by
  rw [PT_iff, fromFormalCoordinates_X]
  exact fun r hr => invMatrixLogCoordinate_mem k (pos_and_lt_one_of_mem_admissibleNormRadii₂ hr).1.le (pos_and_lt_one_of_mem_admissibleNormRadii₂ hr).2

theorem PT_Eul (hHT : openActionHodgeTateData p d e act c up) {G : padicComplexPowerSeries p (d + 1 + e)} (hG : G ∈ allTateCoordinateSubring c up) :
    partialEulerOperator₂ G ∈ allTateCoordinateSubring c up :=
  sum_mem fun _ _ => mul_mem (PT_X _) (PT_der hHT _ hG)

theorem appendedLinearForms_dual_linearFormMatrixInv (hHT : openActionHodgeTateData p d e act c up) {K : Type} [Field K] (io : ℂ_[p] →+* K)
    (x : Fin (d + 1 + e) → ℤ_[p]) (v : Fin (d + 1 + e) → K) :
    ∑ k, io (appendedLinearForms c up k (toV p x)) * ∑ i, io (linearFormMatrixInv c up k i) * v i =
      ∑ i, io (GaussFieldAbelConverse.zc p (x i)) * v i := by
  have h1 : ∀ i, ∑ k, appendedLinearForms c up k (toV p x) * linearFormMatrixInv c up k i = GaussFieldAbelConverse.zc p (x i) := by
    intro i
    have hF : ∀ k, appendedLinearForms c up k (toV p x) = ∑ m, GaussFieldAbelConverse.zc p (x m) * linearFormMatrix c up m k := fun k =>
      AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single _ (continuous_appendedLinearForms hHT k) _
    have h2 := congrFun (Matrix.vecMul_vecMul (fun m => GaussFieldAbelConverse.zc p (x m)) (linearFormMatrix c up) (linearFormMatrixInv c up)) i
    rw [linearFormMatrix_mul_linearFormMatrixInv hHT, Matrix.vecMul_one] at h2
    rw [← h2, Finset.sum_congr rfl fun k _ => by rw [hF k]]
    rfl
  rw [Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h1 i, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]

theorem constantCoeff_Lx (x : Fin (d + 1 + e) → ℤ_[p]) : constantCoeff (linearFormInCoordinates c up x) = 0 := by
  simp [linearFormInCoordinates]

theorem pderiv_Lx (x : Fin (d + 1 + e) → ℤ_[p]) (k : Fin (d + 1 + e)) :
    pderiv (R := ℂ_[p]) k (linearFormInCoordinates c up x) = C (appendedLinearForms c up k (toV p x)) := by
  rw [linearFormInCoordinates, map_sum, Finset.sum_eq_single k]
  · rw [pderiv_C_mul_padicComplex, pderiv_X_self, mul_one]
  · intro b _ hb
    rw [pderiv_C_mul_padicComplex, pderiv_X_of_ne hb, mul_zero]
  · simp

theorem comp_der (a : MvPowerSeries (Fin 1) ℂ_[p]) (x : Fin (d + 1 + e) → ℤ_[p]) (k : Fin (d + 1 + e)) :
    pderiv (R := ℂ_[p]) k (oneVarSubst a (linearFormInCoordinates c up x)) =
      C (appendedLinearForms c up k (toV p x)) * oneVarSubst (pderiv (R := ℂ_[p]) 0 a) (linearFormInCoordinates c up x) := by
  rw [oneVarSubst, pderiv_subst_chain_rule₃ fun _ => constantCoeff_Lx x, Fin.sum_univ_one, pderiv_Lx, mul_comm, oneVarSubst]

section Hol
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC)
  {β : (Fin (d + 1 + e) → ℤ_[p]) → CC} (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
include hβ

theorem evH_tau_comp_Lx (hHT : openActionHodgeTateData p d e act c up) (x : Fin (d + 1 + e) → ℤ_[p])
    (a : MvPowerSeries (Fin 1) ℂ_[p]) :
    lineEvalRingHom io (coordinatePointOfBeta c up io β) (oneVarSubst a (linearFormInCoordinates c up x)) = lineEvalRingHom io (fun _ : Fin 1 => β x) a := by
  refine lineEvalRingHom_oneVarSubst io _ a (constantCoeff_Lx x) ?_
  rw [hβ x, ← appendedLinearForms_dual_linearFormMatrixInv hHT io x, linearFormInCoordinates, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, lineEvalRingHom_C, lineEvalRingHom_X, map_mul, mul_assoc]
  rfl

theorem hol_powerSeries_C (a : CC) : Hol β (PowerSeries.C a) := fun r _ =>
  Hv.holR_conv (by rw [hβ]; simp) (Hv.conv_powerSeries_C r a)

variable [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] (fn : FunAuxiliaryStatement p) (hio : ∀ a, ‖io a‖ = ‖a‖)
include fn hio

theorem hol_add_powerSeries {f g : PowerSeries CC} (hf : Hol β f) (hg : Hol β g) : Hol β (f + g) := fun r hr =>
  ((fn CC io _ β hio hβ).1 r hr f g (hf r hr) (hg r hr)).1

theorem hol_mul_powerSeries {f g : PowerSeries CC} (hf : Hol β f) (hg : Hol β g) : Hol β (f * g) := fun r hr =>
  ((fn CC io _ β hio hβ).1 r hr f g (hf r hr) (hg r hr)).2.1

theorem hol_der {f : PowerSeries CC} (hf : Hol β f) : Hol β (PowerSeries.derivative (R := CC) f) := fun r hr =>
  ((fn CC io _ β hio hβ).1 r hr f f (hf r hr) (hf r hr)).2.2.1

theorem hol_lineEvalRingHom_of_mem_allTate (hHT : openActionHodgeTateData p d e act c up) {G : padicComplexPowerSeries p (d + 1 + e)} (hG : G ∈ allTateCoordinateSubring c up) :
    Hol β (lineEvalRingHom io (coordinatePointOfBeta c up io β) G) := by
  rw [← lineEval_eq_lineEvalRingHom, ← onS_fromFormalCoordinates_eq_lineEval hHT]
  exact ((fn CC io _ β hio hβ).2.2.2.2.2.2.2.2.2 _ (PT_iff.1 hG)).1
end Hol

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
