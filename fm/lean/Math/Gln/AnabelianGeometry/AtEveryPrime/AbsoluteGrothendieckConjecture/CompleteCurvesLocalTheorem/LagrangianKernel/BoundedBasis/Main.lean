import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.TwistedWedgeAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.ClearingDenominators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.DualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section

theorem boundedBasis_of_orth_of_RR_atEveryPrime (p : ℕ) [Fact p.Prime] : Orth_Cut → AlmostInvariantFunctionsSmallAtEveryPrime p → frameNormAndGramInverseAtEveryPrime p := by
  intro hOr hRR h R D CE
  obtain ⟨cR, hcR⟩ := hRR h D.toPBAtEveryPrime
  obtain ⟨CF, n0, hN⟩ := D.nrm
  obtain ⟨Co, hCo, hO⟩ := hOr D.m (|cR| * |CF|)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨max |CF| ((Co * p) ^ 2 * |CE|), n0, fun n hn e g hF hst => ?_⟩
  have hD : spectralNormBoundsComponentsAtEveryPrime D.toPBAtEveryPrime n |CF| := spectralNormBoundsComponents_mono_atEveryPrime (hN n hn).2 (le_abs_self _)
  have hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n := ⟨(hN n hn).1, sp_pos_of_spectralNormBoundsComponents_atEveryPrime hD⟩
  have he : ∀ i r, D.A n D.F (wg D.cu (e i) r) := fun i r => (hF.1 i).1.2.2.2 r
  have hst' : ∀ σ i, wg D.cu (D.star σ (e i)) = wg D.cu (e i) := fun σ i => by
    ext1 q
    have := congrFun (hst σ i) q
    simp only [wg, Pi.sub_apply, Pi.zero_apply] at this ⊢
    linear_combination this
  obtain ⟨V, v1, v2, v3, v4⟩ := hO (bkΦAtEveryPrime hG) (R * R) (fun v => ‖v‖) D.Γ (bkσAtEveryPrime hG) (twistedWedgeActionHomAtEveryPrime hG) (convergentFractionSubfieldAtEveryPrime hG)
    (convergentFractionSubfieldAtEveryPrime hG).toAddSubgroup (fun i r => toLevelFractionFieldAtEveryPrime hG (wg D.cu (e i) r)) (fun c v => norm_smul c v)
    (fun v w => (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun r =>
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_le_pi_norm v r) (norm_le_pi_norm w r)))
    ⟨1, one_pos, fun v => (one_mul _).le⟩ (twistedWedgeAction_smul_atEveryPrime hG) (norm_twistedWedgeAction_atEveryPrime hG)
    (fun σ c hc => (convergentFractionSubfieldAtEveryPrime hG).sub_mem (bkσ_P_atEveryPrime hG σ hc) hc) (fun c hc q hq => (convergentFractionSubfieldAtEveryPrime hG).mul_mem hc hq)
    (exists_convergentFraction_near_of_almostInvariant_atEveryPrime hG (abs_nonneg _) (abs_nonneg _) hD (almostInvariantSmall_abs_atEveryPrime (hcR n))) (linearIndependent_wedge_of_frame_atEveryPrime hG hF)
    (fun σ i => by rw [twistedWedgeAction_map_wedge_atEveryPrime hG σ _ (he i), hst'])
  have hπ := planeConst_mem_and_gaussNorm_eq_norm_atEveryPrime (D := D.toPBAtEveryPrime) (n := n) (natCast_mem D.F p)
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_rescaled_almostOrthogonal_basis (convergentFractionSubfieldAtEveryPrime hG) (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG hπ.1) hp
    (by rw [norm_toLevelFractionField_of_convergent_atEveryPrime hG hπ.1, hπ.2, D.norm_p]) _ (linearIndependent_wedge_of_frame_atEveryPrime hG hF) V v1 v2 v3 v4
  refine exists_Tri_of_norm_inv_gram_le_atEveryPrime hG hF (le_max_of_le_left (abs_nonneg _)) (spectralNormBoundsComponents_mono_atEveryPrime hD (le_max_left _ _)) W w1 w2
    (fun k => (w4 k).2) fun i k => ?_
  refine (norm_inv_gramMatrix_le (fractionFieldInvolutionAtEveryPrime hG) (fractionFieldInvolution_norm_atEveryPrime hG) (fractionFieldInvolution_involutive_atEveryPrime hG) _ W _ w2 (gramMatrix_map_det_ne_zero_of_frame_atEveryPrime hG hF) hCo.le (by linarith) one_pos
    (E := |CE| * (p : ℝ) ^ n) (by positivity) w3 (fun k => (w4 k).1) (fun r0 => ?_) i k).trans ?_
  · obtain ⟨z, z1, z2⟩ := exists_dual_vector_norm_le₂_atEveryPrime hG hF r0
    exact ⟨_, z, by rw [norm_neg, norm_one], z1, z2⟩
  · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
