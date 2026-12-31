import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.TestFunctionBound
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ProperOrbitMap
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalJointIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF


section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem splitQuotientMeasure_isFiniteMeasureOnCompacts : IsFiniteMeasureOnCompacts Q.splitQuotientMeasure := by
  have := Q.D.haar
  unfold QS.splitQuotientMeasure
  exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top

theorem mu_fin (n r j : ℕ) : IsFiniteMeasureOnCompacts ((Measure.pi fun _ : QL.Tri (j + r - n + 1) => Q.splitQuotientMeasure).prod (Q.FactoredOrbitalMeasure n r j)) := by
  have := Q.D.haar
  have := splitQuotientMeasure_isFiniteMeasureOnCompacts Q
  unfold QS.FactoredOrbitalMeasure
  infer_instance

theorem main : SplitJointIntegrableOfProperOrbit := by
  unfold SplitJointIntegrableOfProperOrbit SplitOrbitalJointIntegrable
  intro F k _ _ _ _ _ hO G m r' hmr Q ω Φ hT j hj1 hj2 g₁ g₂
  have hrn : r' + 1 ≤ m + 1 := by omega
  have hu1 : IsUnit g₁.val.det := Matrix.isUnits_det_units g₁
  have hu2 : IsUnit g₂.val.det := Matrix.isUnits_det_units g₂
  set κ := Ring.inverse (upperLeftBlockEmbed (m + 1) g₁.val).det * (upperLeftBlockEmbed (m + 1) g₂.val).det with hκdef
  have hκ : κ ≠ 0 := by
    rw [hκdef, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (det_upperLeftBlockEmbed_ne_zero hrn _ hu1)) (det_upperLeftBlockEmbed_ne_zero hrn _ hu2)
  obtain ⟨R, hR⟩ := supp_bdd Q (by omega) hT κ hκ
  obtain ⟨M, hM⟩ := phi_bdd Q hT κ hκ R
  obtain ⟨R'', hR''⟩ := hO G Q (m + 1) (r' + 1) j hmr (by omega) hj1 hj2 g₁.val g₂.val hu1 hu2 R
  set R' := max R'' 0
  have hR' : ∀ U p, (∀ i c, ‖sM Q (m + 1) (r' + 1) j g₁.val g₂.val U p i c‖ ≤ R) → ‖(U, p)‖ ≤ R' := by
    intro U p hb
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hR'' U p hb
    have h0 : (0 : ℝ) ≤ R' := le_max_right _ _
    have e : ∀ {ι : Type} [Fintype ι] (f : ι → Q.x.K), (∀ t, ‖f t‖ ≤ R'') → ‖f‖ ≤ R' := fun f hf =>
      (pi_norm_le_iff_of_nonneg h0).2 fun t => (hf t).trans (le_max_left _ _)
    refine norm_prod_le_iff.2 ⟨e _ h1, norm_prod_le_iff.2 ⟨e _ h2, norm_prod_le_iff.2 ⟨e _ h3,
      norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨e _ h4, e _ h5⟩, norm_prod_le_iff.2 ⟨e _ h6, e _ h7⟩⟩⟩⟩⟩
  have := mu_fin Q (m + 1) (r' + 1) j
  have hdet : ∀ q : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × SplitSectionParameters Q (m + 1) (r' + 1) j,
      (sM Q (m + 1) (r' + 1) j g₁.val g₂.val q.1 q.2).det = κ := fun q => det_orbitPoint_eq_inverse_mul Q _ _ j hrn hj1 _ _ _ _
  have hΦc : Continuous fun q : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × SplitSectionParameters Q (m + 1) (r' + 1) j =>
      Φ (sM Q (m + 1) (r' + 1) j g₁.val g₂.val q.1 q.2) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    exact (phi_cont Q hT _ (by rw [hdet q]; exact isUnit_iff_ne_zero.2 hκ)).comp
      ((continuous_orbitPoint Q _ _ j hrn hj1 g₁.val g₂.val).continuousAt)
  have hc : Continuous fun q : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × SplitSectionParameters Q (m + 1) (r' + 1) j =>
      Q.FactoredOrbitalIntegrand (m + 1) (r' + 1) j Φ g₁.val g₂.val q.1 q.2 := by
    simp only [factoredOrbitalIntegrand_eq]
    refine (hΦc.mul ((Complex.continuous_conj).comp ((superdiagChar_continuous Q _).comp ?_))).mul ((superdiagChar_continuous Q _).comp ?_)
    · exact factoredUnipotentSection_cont Q _ _ j (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact factoredUnipotentSection_cont Q _ _ j continuous_const continuous_const (by fun_prop) (by fun_prop)
  refine Integrable.mono' (g := (Metric.closedBall (0 : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × SplitSectionParameters Q (m + 1) (r' + 1) j) R').indicator
    (fun _ => max M 0)) ?_ hc.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  · refine (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 ?_
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  · by_cases h0 : Φ (sM Q (m + 1) (r' + 1) j g₁.val g₂.val q.1 q.2) = 0
    · rw [factoredOrbitalIntegrand_eq, h0, zero_mul, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
    · have hb := hR _ h0 (hdet q)
      have hq : q ∈ Metric.closedBall (0 : (QL.Tri (j + (r' + 1) - (m + 1) + 1) → Q.x.K) × SplitSectionParameters Q (m + 1) (r' + 1) j) R' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hR' q.1 q.2 hb
      rw [Set.indicator_of_mem hq, factoredOrbitalIntegrand_eq, norm_mul, norm_mul, RCLike.norm_conj]
      simp only [QS.splitOrbitalSuperdiagonalCharacter, Circle.norm_coe, mul_one]
      exact (hM _ (hdet q) hb).trans (le_max_left _ _)
end
end ArtinGaloisProofs.SplitOrbitalJointIntegrability
