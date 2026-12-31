module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Generator

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem two_pow_le_frameJacobianSize (g : ℕ) : 2 ^ g ≤ frameH g := by
  unfold frameH
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem two_pow_le_gradientDetCoeffSize (g : ℕ) : 2 ^ g ≤ gradientDetCoeffSize g := by
  unfold gradientDetCoeffSize
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem formRelated_thetaConstant (hM : 0 < M) {C : ℕ} (hvan : SlopeVanishing g M C) (hC : 1 ≤ C)
    (a : Characteristic g M) :
    FormRelated (formSize g M 1 (2 ^ g) 0 C 1) M 1 fun τ => thetaConstant M τ a := by
  refine formRelated_of_generator hM hvan hC le_rfl le_rfl one_pos _ (thetaNull M a) (fun κ => twistTheta κ a)
    (thetaNull_mem_modularRing M a) (fun x => by rw [thetaNull_apply, pow_one]) (fun Γ => ?_)
    fun κ => (intSeries_thetaNull hM (κ.1 a)).levelRoot_pow_smul hM _
  rw [pullback_twistTheta hM, Nat.cast_one, one_smul]

theorem formRelated_frameJacobian (hM : 0 < M) {C : ℕ} (hvan : SlopeVanishing g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    FormRelated (formSize g M (frameDeg g) (frameH g) (frameE g) C (M ^ (2 * relDim g))) M (frameDegree g)
      fun τ => frameJacobian M τ f := by
  refine formRelated_of_generator (k := frameDegree g) hM hvan hC (by unfold frameDegree; omega) (two_pow_le_frameJacobianSize g)
    (pow_pos hM _) _ (frameForm M f) (fun κ => ((M : ℂ) ^ (2 * relDim g)) • twistFrame κ f)
    (frameForm_mem_modularRing M f) (frameForm_apply M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, pullback_twistFrame hM, Nat.cast_pow]
  · rw [twistFrame, smul_comm]
    exact (intSeries_frameForm hM (κ.1 ∘ f)).levelRoot_pow_smul hM _

theorem formRelated_gradientDeterminant (hM : 0 < M) {C : ℕ} (hvan : SlopeVanishing g M C) (hC : 1 ≤ C)
    (E : Fin g → Characteristic g M) :
    FormRelated (formSize g M (g + 2) (gradientDetCoeffSize g) (gradientDetGrowthExponent g) C (M ^ g)) M (g + 2)
      fun τ => gradientDeterminant M τ E := by
  refine formRelated_of_generator hM hvan hC (by omega) (two_pow_le_gradientDetCoeffSize g) (pow_pos hM _) _ (gradientForm M E)
    (fun κ => ((M : ℂ) ^ g) • twistGradient κ E) (gradientForm_mem_modularRing M E) (gradientForm_apply M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, pullback_twistGradient hM, Nat.cast_pow]
  · rw [twistGradient, smul_comm]
    exact (intSeries_gradientForm hM (κ.1 ∘ E)).levelRoot_pow_smul hM _

end AbcNumberFields.ThetaHeights.Relations
