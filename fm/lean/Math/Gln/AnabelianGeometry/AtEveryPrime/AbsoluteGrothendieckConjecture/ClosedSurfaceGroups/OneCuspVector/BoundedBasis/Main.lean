import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.BoundedBasis.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.BoundedBasis.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.BoundedBasis.ClearingDenominators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.BoundedBasis.DualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.DualCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem boundedBasis_of_orth_of_rr_atEveryPrime (p : ℕ) [Fact p.Prime] : Orth_Cut → AlmostInvariantFunctionsSmallAtEveryPrime p → frameNormAndGramInverseBoundAtEveryPrime p := by
  intro hOr hRR h R D CE
  obtain ⟨cR, hcR⟩ := hRR h D.toPBAtEveryPrime
  obtain ⟨CF, n0, hN⟩ := D.nrm
  obtain ⟨Co, hCo, hO⟩ := hOr D.m (|cR| * |CF|)
  obtain ⟨n1, hn1⟩ := eventually_not_small_of_ne_zero_atEveryPrime D.toPBAtEveryPrime (exists_dual_cycles_atEveryPrime D).1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hom := denominators_expConvergenceRadius_pos p
  have hκ : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  refine ⟨max |CF| ((Co * p) ^ 2 * (‖D.cr‖ * (expConvergenceRadius p / p))⁻¹ * |CE|), max n0 n1,
    fun n hn n' e g hF hst => ?_⟩
  have hD : spectralNormBoundsComponentsAtEveryPrime D.toPBAtEveryPrime n |CF| := spectralNormBoundsComponents_mono_atEveryPrime (hN n ((le_max_left _ _).trans hn)).2 (le_abs_self _)
  have hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n := ⟨(hN n ((le_max_left _ _).trans hn)).1, sp_pos_of_spectralNormBoundsComponents_atEveryPrime hD⟩
  have he : ∀ i r, D.A n D.F (e i r) := fun i r => (hF.1 i).1.1 r
  obtain ⟨V, v1, v2, v3, v4⟩ := hO (bkΦAtEveryPrime hG) R (fun v => ‖v‖) D.Γ (bkσAtEveryPrime hG) (twistedVectorActionAtEveryPrime hG) (convergentFractionSubfieldAtEveryPrime hG) (convergentFractionSubfieldAtEveryPrime hG).toAddSubgroup
    (fun i r => toLevelFractionFieldAtEveryPrime hG (e i r)) (fun c v => norm_smul c v)
    (fun v w => (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun r =>
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_le_pi_norm v r) (norm_le_pi_norm w r)))
    ⟨1, one_pos, fun v => (one_mul _).le⟩ (twistedVectorAction_smul_atEveryPrime hG) (twistedVectorAction_norm_atEveryPrime hG)
    (fun σ c hc => (convergentFractionSubfieldAtEveryPrime hG).sub_mem (bkσ_P_atEveryPrime hG σ hc) hc) (fun c hc q hq => (convergentFractionSubfieldAtEveryPrime hG).mul_mem hc hq)
    (exists_convergentFraction_near_of_almostInvariant_atEveryPrime hG (abs_nonneg _) (abs_nonneg _) hD (almostInvariantSmall_abs_atEveryPrime (hcR n))) (linearIndependent_frame_fractionField_atEveryPrime hG hF)
    (fun σ i => by rw [twistedVectorAction_j_atEveryPrime hG σ _ (he i), hst])
  have hπ := planeConst_mem_and_gaussNorm_eq_norm_atEveryPrime (D := D.toPBAtEveryPrime) (n := n) (natCast_mem D.F p)
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_rescaled_almostOrthogonal_basis (convergentFractionSubfieldAtEveryPrime hG) (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG hπ.1) hp
    (by rw [norm_toLevelFractionField_of_convergent_atEveryPrime hG hπ.1, hπ.2, D.norm_p]) _ (linearIndependent_frame_fractionField_atEveryPrime hG hF) V v1 v2 v3 v4
  refine exists_tri_of_gram_inv_norm_le_atEveryPrime hG hF (le_max_of_le_left (abs_nonneg _)) (spectralNormBoundsComponents_mono_atEveryPrime hD (le_max_left _ _)) W w1 w2
    (fun k => (w4 k).2) fun i k => ?_
  obtain ⟨kk, hk1, hk2⟩ := exists_pow_smul_radius_div_le_ga_atEveryPrime (D := D) (n := n) (hn1 n ((le_max_right _ _).trans hn))
  have hr := D.r_pos n
  have hτ : 0 < D.r n * (expConvergenceRadius p / p) := by positivity
  refine (norm_inv_gramMatrix_le (fractionFieldInvolutionAtEveryPrime hG) (fractionFieldInvolution_norm_atEveryPrime hG) (fractionFieldInvolution_involutive_atEveryPrime hG) _ W _ w2 (gramMatrixInPlane_leftMulJacobian_atEveryPrime hG hF) hCo.le (by linarith) hτ
    (E := |CE| * (p : ℝ) ^ n * (p : ℝ) ^ n) (by positivity) w3 (fun k => (w4 k).1) (fun r0 => ?_) i k).trans ?_
  · have hX := boundedRing_X_mem_atEveryPrime (D := D) (n := n)
    obtain ⟨z, z1, z2⟩ := exists_dual_vector_norm_le_atEveryPrime hG hF (levelRing_mul_atEveryPrime (levelRing_of_convergent_atEveryPrime hX) (levelRing_of_convergent_atEveryPrime hk1)) r0 kk rfl
    refine ⟨_, z, ?_, z1, z2⟩
    rw [norm_neg, toLevelFractionField_mul_atEveryPrime hG (levelRing_of_convergent_atEveryPrime hX) (levelRing_of_convergent_atEveryPrime hk1), norm_mul, norm_toLevelFractionField_of_convergent_atEveryPrime hG hX, norm_toLevelFractionField_of_convergent_atEveryPrime hG hk1,
      show D.ga n PowerSeries.X = D.r n from (T2_X (D.r_pos n) (D.ρ_pos n)).2]
    exact mul_le_mul_of_nonneg_left hk2 hr.le
  · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [show D.r n = (p : ℝ) ^ n * ‖D.cr‖ from rfl]
    field_simp

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
