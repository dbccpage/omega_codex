import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.IntegrandSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalConvergence
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G)

def SplitOrbitBound (n r j : ℕ) : Prop :=
  ∀ R : ℝ, ∃ R' : ℝ, ∀ U p, EB (SplitOrbitPoint Q n r j U p) R → EB (SplitOrbitPoint Q n r j U p)⁻¹ R → ‖U‖ ≤ R' ∧ ‖p‖ ≤ R'

theorem q_haar' : Q.splitQuotientMeasure.IsAddHaarMeasure := by
  have := Q.D.haar
  unfold QS.splitQuotientMeasure
  refine Measure.IsAddHaarMeasure.smul _ ?_ ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (two_mul_splitDelta_ne_zero Q)) _)).ne'

theorem continuous_unitriangularChar {l : ℕ} : Continuous fun U : QL.Tri l → Q.x.K => Q.splitUnipotentCharacter U := by
  have hψ := Q.D.cont
  unfold QS.splitUnipotentCharacter
  refine (continuous_subtype_val.comp hψ).comp ?_
  refine continuous_finset_sum _ fun i _ => ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

theorem integ {n r j : ℕ} (hr : r ≤ j) (hj : j < n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (a₁ a₂ : Q.x.G r) (hB : SplitOrbitBound Q n r j) :
    (∀ U, Integrable (Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U) (Q.FactoredOrbitalMeasure n r j)) ∧
    Integrable (fun U => (∫ p, Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j) * conj (Q.splitUnipotentCharacter U))
      (Measure.pi fun _ => Q.splitQuotientMeasure) := by
  have := Q.D.haar
  have := q_haar' Q
  have hfin : IsFiniteMeasureOnCompacts (Q.FactoredOrbitalMeasure n r j) := by unfold QS.FactoredOrbitalMeasure; infer_instance
  obtain ⟨R, hR⟩ := supp Q hr hj hΦ a₁ a₂
  obtain ⟨R', hR'⟩ := hB R
  have hz : ∀ U p, (R' < ‖U‖ ∨ R' < ‖p‖) → Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p = 0 := by
    intro U p h
    rw [factoredOrbitalIntegrand_eq]
    by_contra hne
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have := hR' U p (hR U p h1).1 (hR U p h1).2
    rcases h with h | h <;> linarith [this.1, this.2]
  have hc := cont_f Q hr hj hΦ a₁ a₂
  refine ⟨fun U => ?_, ?_⟩
  · refine (hc.comp (Continuous.prodMk_right U)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : PT Q.x.K n r j) R') fun p hp => ?_
    exact hz U p (Or.inr (by simpa [mem_closedBall_zero_iff, not_le] using hp))
  · have hint : ∀ U, ∫ p, Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j =
        ∫ p in Metric.closedBall (0 : PT Q.x.K n r j) R', Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j := fun U =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
        hz U p (Or.inr (by simpa [mem_closedBall_zero_iff, not_le] using hp))).symm
    have hcg : Continuous fun U => ∫ p, Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j := by
      rw [show (fun U => ∫ p, Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j) = fun U =>
        ∫ p in Metric.closedBall (0 : PT Q.x.K n r j) R', Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j from funext hint]
      exact continuous_parametric_integral_of_continuous (f := fun U p => Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p) hc
        (isCompact_closedBall _ _)
    refine (hcg.mul (Complex.continuous_conj.comp (continuous_unitriangularChar Q))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : QL.Tri (j + r - n + 1) → Q.x.K) R') fun U hU => ?_
    have hi0 : ∫ p, Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun p => hz U p (Or.inl (by simpa [mem_closedBall_zero_iff, not_le] using hU)))
    show (∫ p, Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val U p ∂Q.FactoredOrbitalMeasure n r j) * conj (Q.splitUnipotentCharacter U) = 0
    rw [hi0, zero_mul]

theorem splitOrbitalIntegrable_of_orbit_bound (hB : ∀ (G : Glob F k) (Q : QS G) (n r j : ℕ), 2 * r < n → r ≤ j → j < n → SplitOrbitBound Q n r j) :
    SplitOrbitalIntegrable (F := F) (k := k) := by
  intro G m r' hm Q ω Φ hΦ j hj1 hj2 g₁ g₂
  exact integ Q hj1 hj2 hΦ g₁ g₂ (hB G Q (m + 1) (r' + 1) j hm hj1 hj2)

end ArtinGaloisProofs.SplitOrbitalConvergence
