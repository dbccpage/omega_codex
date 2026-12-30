import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivationUniqueness

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter
  Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem logLinearForm_add {h : ℕ} (x y : Fin h → ℂ_[p]) :
    logLinearForm p (x + y) = logLinearForm p x + logLinearForm p y := by
  simp only [logLinearForm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem logLinearForm_smul {h : ℕ} (b : ℂ_[p]) (x : Fin h → ℂ_[p]) :
    logLinearForm p (b • x) = C b * logLinearForm p x := by
  simp only [logLinearForm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem logLinearForm_zero {h : ℕ} : logLinearForm p (0 : Fin h → ℂ_[p]) = 0 := by
  simp [logLinearForm]

theorem logLinearForm_sub {h : ℕ} (x y : Fin h → ℂ_[p]) :
    logLinearForm p (x - y) = logLinearForm p x - logLinearForm p y := by
  have := logLinearForm_add (p := p) (x - y) y
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem logLinearForm_single {h : ℕ} (i : Fin h) :
    logLinearForm p (Pi.single i 1) = logOneAddXPadicComplex p i := by
  unfold logLinearForm
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem logDerivation_logOneAddX {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[p]) (i : Fin h) :
    logDerivation p P (logOneAddXPadicComplex p i) = logLinearForm p (P *ᵥ Pi.single i 1) := by
  unfold logDerivation logLinearForm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [invariantDerivation_logOneAddX_of_ne p hj, mul_zero, smul_zero])
    (by simp), invariantDerivation_logOneAddX_self, mul_one, smul_eq_C_mul]
  congr 2
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem isUnit_jacobian_det_logOneAddX {h : ℕ} :
    IsUnit (Matrix.det (Matrix.of fun k j : Fin h => coeff (Finsupp.single j 1) (logOneAddXPadicComplex p k))) := by
  have hM : (Matrix.of fun k j : Fin h => coeff (Finsupp.single j 1) (logOneAddXPadicComplex p k)) = 1 := by
    ext k j
    rw [Matrix.of_apply, coeff_logOneAddX, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [if_neg, if_neg (Ne.symm hjk)]
      rintro ⟨-, h2⟩
      simp [hjk] at h2
  rw [hM, Matrix.det_one]
  exact isUnit_one

theorem rescaledActionMatrix_eq_twistedSubstMatrix (hp2 : p ≠ 2) {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (k : ℕ) :
    rescaledActionMatrix p hp2 a U k = twistedSubstMatrix (rankOneBaseCp p).ι a U (sharpRootEpsilonSubOne p hp2 k) := rfl

theorem norm_mulVec_le_sum_mul_vectorSupNorm {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[p]) (w : Fin h → ℂ_[p]) (i : Fin h) :
    ‖(P *ᵥ w) i‖ ≤ (∑ a, ∑ j, ‖P a j‖) * vectorSupNorm p w := by
  have hw : ∀ j, ‖w j‖ ≤ vectorSupNorm p w := fun j => op_le_vnorm (tendstoZeroCofinite_fin w) j
  have hv0 := op_vnorm_nonneg (p := p) w
  calc ‖(P *ᵥ w) i‖ ≤ ∑ j, ‖P i j * w j‖ := by
        show ‖∑ j, P i j * w j‖ ≤ _
        exact norm_sum_le _ _
    _ ≤ ∑ j, ‖P i j‖ * vectorSupNorm p w := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _)
    _ = (∑ j, ‖P i j‖) * vectorSupNorm p w := by rw [Finset.sum_mul]
    _ ≤ (∑ a, ∑ j, ‖P a j‖) * vectorSupNorm p w := by
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a => ∑ j, ‖P a j‖)
          (fun a _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)) hv0

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
