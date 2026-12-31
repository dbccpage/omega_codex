import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.ComparisonMatrix

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix

open Classical in
theorem core_main : Core_Cut := by
  intro CC _ _ _ ι _ r μ δ l0 l1 G H E hr hrμ hδ hδμ hc hGH hO
  have hμ : 0 < μ := (inv_pos.mpr hr).trans_le hrμ
  have hk0 : 0 ≤ δ / μ := by positivity
  have hG : ∀ i j, Conv r (G i j) := fun i j => (hc i j).1
  have hE : ∀ i j, Bd r δ (E i j) := fun i j => (hc i j).2.2
  obtain ⟨hR1, hR2, hR3⟩ := norm_sub_le_refl_symm_trans l1 hμ.le
  let Gbd : Matrix ι ι (PowerSeries CC) := Matrix.of fun i j => if ‖l0 i - l1 j‖ ≤ μ then G i j else 0
  refine ⟨(Gbd * H).map PowerSeries.constantCoeff, fun i k => ?_, fun i j => ?_⟩
  · let w : ι → PowerSeries CC := fun j => H j k
    have hw : ∀ j, isBoundedOnClosedDisc r (w j) := fun j => isBoundedOnClosedDisc_conv (hc j k).2.1
    have hGw : vecGaussNorm r (G *ᵥ w) ≤ 1 := by
      refine vecGaussNorm_le (fun i => ?_) zero_le_one
      rw [show (G *ᵥ w) i = (G * H) i k from rfl, hGH, Matrix.one_apply]
      split_ifs
      · exact closedDiscGaussNorm_le_of_bound bd_one
      · exact closedDiscGaussNorm_le_of_bound (bd_zero zero_le_one)
    have e1 : (1 : Matrix ι ι CC) i k = PowerSeries.constantCoeff ((G * H) i k) := by
      rw [hGH, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [Matrix.sub_apply, Matrix.map_apply, e1, ← map_sub, ← Matrix.sub_apply, ← Matrix.sub_mul]
    have e2 : ((Gbd - G) * H) i k = -∑ j ∈ Finset.univ.filter (fun j => ¬ ‖l0 i - l1 j‖ ≤ μ), G i j * w j := by
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Gbd, w, Matrix.sub_apply, Matrix.of_apply]
      split_ifs <;> ring
    rw [e2]
    refine bd_const (r := r) (bd_neg ?_)
    refine bound_sum_filter_of_bound_classes (fun a b => ‖l1 b - l1 a‖ ≤ μ) hR1 hR2 hR3 _ ?_ _ hr.le hk0 fun j1 hj1 => ?_
    · intro j j' hjj' hj h'
      exact hj (norm_sub_le_trans_ultrametric (l0 i) (l1 j') (l1 j) μ h' hjj')
    · exact bd_mono (farRow_nearColumnsPart_bound hr hrμ hδ hδμ hE hG hO hw j1 i hj1)
        (mul_le_of_le_one_right hk0 ((comparisonMatrix_components_le hr hrμ hδ hδμ hE hG hO hw j1).trans hGw))
  · have hHG : H * G = 1 := mul_eq_one_comm.mp hGH
    rw [← Matrix.map_mul, Matrix.mul_assoc, hHG, Matrix.mul_one]
    simp only [Gbd, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp

end
end AbsoluteGrothendieck.W72.Core
