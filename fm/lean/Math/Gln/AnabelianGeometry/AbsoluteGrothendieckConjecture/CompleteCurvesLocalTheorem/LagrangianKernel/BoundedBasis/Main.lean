import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.BoundedBasis.ClearingDenominators

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

theorem boundedBasis_of_orth_of_RR (p : ℕ) [Fact p.Prime] : Orth_Cut → AlmostInvariantFunctionsSmall p → frameNormAndGramInverse p := by
  intro hOr hRR h R D CE
  obtain ⟨cR, hcR⟩ := hRR h D.toPB
  obtain ⟨CF, n0, hN⟩ := D.nrm
  obtain ⟨Co, hCo, hO⟩ := hOr D.m (|cR| * |CF|)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨max |CF| ((Co * p) ^ 2 * |CE|), n0, fun n hn e g hF hst => ?_⟩
  have hD : spectralNormBoundsComponents D.toPB n |CF| := spectralNormBoundsComponents_mono (hN n hn).2 (le_abs_self _)
  have hG : spectralNormMultiplicative D.toPB n := ⟨(hN n hn).1, sp_pos_of_spectralNormBoundsComponents hD⟩
  have he : ∀ i r, D.A n D.F (wg D.cu (e i) r) := fun i r => (hF.1 i).1.2.2.2 r
  have hst' : ∀ σ i, wg D.cu (D.star σ (e i)) = wg D.cu (e i) := fun σ i => by
    ext1 q
    have := congrFun (hst σ i) q
    simp only [wg, Pi.sub_apply, Pi.zero_apply] at this ⊢
    linear_combination this
  obtain ⟨V, v1, v2, v3, v4⟩ := hO (bkΦ hG) (R * R) (fun v => ‖v‖) D.Γ (bkσ hG) (twistedWedgeActionHom hG) (convergentFractionSubfield hG)
    (convergentFractionSubfield hG).toAddSubgroup (fun i r => toLevelFractionField hG (wg D.cu (e i) r)) (fun c v => norm_smul c v)
    (fun v w => (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun r =>
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_le_pi_norm v r) (norm_le_pi_norm w r)))
    ⟨1, one_pos, fun v => (one_mul _).le⟩ (twistedWedgeAction_smul hG) (norm_twistedWedgeAction hG)
    (fun σ c hc => (convergentFractionSubfield hG).sub_mem (bkσ_P hG σ hc) hc) (fun c hc q hq => (convergentFractionSubfield hG).mul_mem hc hq)
    (exists_convergentFraction_near_of_almostInvariant hG (abs_nonneg _) (abs_nonneg _) hD (almostInvariantSmall_abs (hcR n))) (linearIndependent_wedge_of_frame hG hF)
    (fun σ i => by rw [twistedWedgeAction_map_wedge hG σ _ (he i), hst'])
  have hπ := planeConst_mem_and_gaussNorm_eq_norm (D := D.toPB) (n := n) (natCast_mem D.F p)
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_rescaled_almostOrthogonal_basis (convergentFractionSubfield hG) (toLevelFractionField_mem_convergentFractionSubfield hG hπ.1) hp
    (by rw [norm_toLevelFractionField_of_convergent hG hπ.1, hπ.2, D.norm_p]) _ (linearIndependent_wedge_of_frame hG hF) V v1 v2 v3 v4
  refine exists_Tri_of_norm_inv_gram_le hG hF (le_max_of_le_left (abs_nonneg _)) (spectralNormBoundsComponents_mono hD (le_max_left _ _)) W w1 w2
    (fun k => (w4 k).2) fun i k => ?_
  refine (norm_inv_gramMatrix_le (fractionFieldInvolution hG) (fractionFieldInvolution_norm hG) (fractionFieldInvolution_involutive hG) _ W _ w2 (gramMatrix_map_det_ne_zero_of_frame hG hF) hCo.le (by linarith) one_pos
    (E := |CE| * (p : ℝ) ^ n) (by positivity) w3 (fun k => (w4 k).1) (fun r0 => ?_) i k).trans ?_
  · obtain ⟨z, z1, z2⟩ := exists_dual_vector_norm_le₂ hG hF r0
    exact ⟨_, z, by rw [norm_neg, norm_one], z1, z2⟩
  · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
