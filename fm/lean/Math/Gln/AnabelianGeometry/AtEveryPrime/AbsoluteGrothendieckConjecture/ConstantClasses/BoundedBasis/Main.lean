import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.ClearingDenominators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedBasis.DualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem eventually_not_small_of_ne_zero_atEveryPrime (D : PBAtEveryPrime p h) {a : Fin h → ℤ_[p]} (ha : a ≠ 0) : ∃ n1 : ℕ, ∀ n, n1 ≤ n → ¬ D.InLevelSublattice n a := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc, hl⟩ := D.β_low
  have h1 : 0 < ‖D.β a‖ := (mul_pos hc (norm_pos_iff.2 ha)).trans_le (hl a)
  have h2 : 0 < ‖D.cr‖ * ‖D.β a‖ := mul_pos (norm_pos_iff.2 D.planeConstantNeZero) h1
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (expConvergenceRadius p / (‖D.cr‖ * ‖D.β a‖)) hp
  refine ⟨n1, fun n hn => not_lt.2 ?_⟩
  have h3 := hn1.le.trans (pow_le_pow_right₀ hp.le hn)
  rw [div_le_iff₀ h2, ← mul_assoc] at h3
  exact h3

theorem spectralNormBoundsComponents_mono_atEveryPrime {D : PBAtEveryPrime p h} {n : ℕ} {C C' : ℝ} (hD : spectralNormBoundsComponentsAtEveryPrime D n C) (hC : C ≤ C') : spectralNormBoundsComponentsAtEveryPrime D n C' :=
  fun f T g h1 h2 a ha => (hD f T g h1 h2 a ha).trans (mul_le_mul_of_nonneg_right hC (D.componentNorm_nonneg_and_spectralNorm_nonneg n f).2)

theorem sp_pos_of_spectralNormBoundsComponents_atEveryPrime {D : PBAtEveryPrime p h} {n : ℕ} {C : ℝ} (hD : spectralNormBoundsComponentsAtEveryPrime D n C) (f : IteratedPowerSeries D.K) (hf : D.A n D.F f) (h0 : f ≠ 0) :
    0 < D.sp n f := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨g, hg⟩ := D.A_rep le_rfl hΞ hf
  refine lt_of_le_of_ne (D.componentNorm_nonneg_and_spectralNorm_nonneg n f).2 fun hs => h0 ?_
  rw [hg.1]
  refine Finset.sum_eq_zero fun a ha => ?_
  by_cases hga : g a = 0
  · rw [hga, mul_zero]
  · have h1 := hD f Ξ g hg (D.Xi_sep hΞ) a ha
    rw [← hs, mul_zero] at h1
    exact absurd (ga_pos_of_T2_atEveryPrime (hg.2 a ha).1 hga) (not_lt.2 h1)

theorem almostInvariantSmall_abs_atEveryPrime {D : PBAtEveryPrime p h} {cR : ℝ} {n : ℕ} (hR : almostInvariantSmallAtEveryPrime D n cR) : almostInvariantSmallAtEveryPrime D n |cR| := by
  intro a ha g k hg hk hk0 ε hε
  have hkp := ga_pos_of_T2_atEveryPrime hk.1 hk0
  have h0 : 0 ≤ ε := by
    have h1 := hε 1 (by rw [map_one]; simpa using (D.Tn_zero_add_neg_act n).1)
    have h2 := (g2_nonneg (D.r_pos n) (D.ρ_pos n) _).trans h1
    exact nonneg_of_mul_nonneg_left h2 (by positivity)
  refine (hR a ha g k hg hk hk0 ε hε).trans ?_
  gcongr
  exact le_abs_self _

theorem boundedBasis_of_orthogonality_atEveryPrime (p : ℕ) [Fact p.Prime] : Orth_Cut → AlmostInvariantFunctionsSmallAtEveryPrime p → GramInverseNormBoundAtEveryPrime p := by
  intro hOr hRR h R D CE
  obtain ⟨cR, hcR⟩ := hRR h D.toPBAtEveryPrime
  obtain ⟨CF, n0, hN⟩ := D.nrm
  obtain ⟨nc, xc, hxc, hD2⟩ := D.D2
  obtain ⟨Co, hCo, hO⟩ := hOr D.m (|cR| * |CF|)
  choose n1 hn1 using fun c => eventually_not_small_of_ne_zero_atEveryPrime D.toPBAtEveryPrime (hxc c)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hom := denominators_expConvergenceRadius_pos p
  have hτ : 0 < (expConvergenceRadius p / p) ^ nc := by positivity
  refine ⟨max |CF| ((Co * p) ^ 2 * ((expConvergenceRadius p / p) ^ nc)⁻¹ * |CE|), max n0 (Finset.univ.sup n1),
    fun n hn n' e g hF hst => ?_⟩
  have hD : spectralNormBoundsComponentsAtEveryPrime D.toPBAtEveryPrime n |CF| := spectralNormBoundsComponents_mono_atEveryPrime (hN n ((le_max_left _ _).trans hn)).2 (le_abs_self _)
  have hG : spectralNormMultiplicativeAtEveryPrime D.toPBAtEveryPrime n := ⟨(hN n ((le_max_left _ _).trans hn)).1, sp_pos_of_spectralNormBoundsComponents_atEveryPrime hD⟩
  have he : ∀ i r, D.A n D.F (e i r) := fun i r => (hF.1 i).1.1 r
  obtain ⟨V, v1, v2, v3, v4⟩ := hO (bkΦAtEveryPrime hG) R (fun v => ‖v‖) D.Γ (bkσAtEveryPrime hG) (bkbAtEveryPrime hG) (convergentFractionSubfieldAtEveryPrime hG) (convergentFractionSubfieldAtEveryPrime hG).toAddSubgroup
    (fun i r => toLevelFractionFieldAtEveryPrime hG (e i r)) (fun c v => norm_smul c v)
    (fun v w => (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun r =>
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_le_pi_norm v r) (norm_le_pi_norm w r)))
    ⟨1, one_pos, fun v => (one_mul _).le⟩ (scaledTwistedAction_smul_atEveryPrime hG) (norm_scaledTwistedAction_atEveryPrime hG)
    (fun σ c hc => (convergentFractionSubfieldAtEveryPrime hG).sub_mem (bkσ_P_atEveryPrime hG σ hc) hc) (fun c hc q hq => (convergentFractionSubfieldAtEveryPrime hG).mul_mem hc hq)
    (exists_convergentFraction_near_of_almostInvariant_atEveryPrime hG (abs_nonneg _) (abs_nonneg _) hD (almostInvariantSmall_abs_atEveryPrime (hcR n))) (linearIndependent_frame_fractionField₂_atEveryPrime hG hF)
    (fun σ i => by rw [fractionTwist_toFractionField_atEveryPrime hG σ _ (he i), hst])
  have hπ := planeConst_mem_and_gaussNorm_eq_norm_atEveryPrime (D := D.toPBAtEveryPrime) (n := n) (natCast_mem D.F p)
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_rescaled_almostOrthogonal_basis (convergentFractionSubfieldAtEveryPrime hG) (toLevelFractionField_mem_convergentFractionSubfield_atEveryPrime hG hπ.1) hp
    (by rw [norm_toLevelFractionField_of_convergent_atEveryPrime hG hπ.1, hπ.2, D.norm_p]) _ (linearIndependent_frame_fractionField₂_atEveryPrime hG hF) V v1 v2 v3 v4
  refine exists_tri_of_gram_inverse_bound_atEveryPrime hG hF (le_max_of_le_left (abs_nonneg _)) (spectralNormBoundsComponents_mono_atEveryPrime hD (le_max_left _ _)) W w1 w2
    (fun k => (w4 k).2) fun i k => ?_
  choose kk hk1 hk2 using fun c => exists_pow_smul_near_boundary_atEveryPrime (D := D) (n := n)
    (hn1 c n ((Finset.le_sup (Finset.mem_univ c)).trans ((le_max_right _ _).trans hn)))
  refine (norm_inv_gramMatrix_le (fractionFieldInvolutionAtEveryPrime hG) (fractionFieldInvolution_norm_atEveryPrime hG) (fractionFieldInvolution_involutive_atEveryPrime hG) _ W _ w2 (det_map_planeGramMatrix_ne_zero_atEveryPrime hG hF) hCo.le (by linarith) hτ
    (E := |CE| * (p : ℝ) ^ n) (by positivity) w3 (fun k => (w4 k).1) (fun r0 => ?_) i k).trans ?_
  · obtain ⟨η, h1, h2, h3⟩ := hD2 kk r0
    have hQ := levelRing_prod_atEveryPrime Finset.univ _ fun c _ => levelRing_of_convergent_atEveryPrime (hk1 c)
    obtain ⟨z, z1, z2⟩ := exists_dual_vector_norm_le₃_atEveryPrime hG hF hQ r0 (h1 n') h2 h3
    refine ⟨_, z, ?_, z1, z2⟩
    rw [norm_neg, toLevelFractionField_prod_atEveryPrime hG _ _ fun c _ => levelRing_of_convergent_atEveryPrime (hk1 c), norm_prod]
    calc (expConvergenceRadius p / p) ^ nc = ∏ _c : Fin nc, expConvergenceRadius p / p := by simp [div_pow]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun c _ => by
        rw [norm_toLevelFractionField_of_convergent_atEveryPrime hG (hk1 c)]
        exact hk2 c
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end

end AbsoluteGrothendieck.ConstantClassPlane.BoundedBasis
