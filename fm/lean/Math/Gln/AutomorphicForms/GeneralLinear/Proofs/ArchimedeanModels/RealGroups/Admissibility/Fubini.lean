import Mathlib

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityConjugationInvariance

variable {G : Type} [TopologicalSpace G] [Group G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace G]

theorem continuous_integral_mul_right_translate (m : Measure G) [IsFiniteMeasure m] {K : Set G} (hK : IsCompact K) (hm : ∀ᵐ o ∂m, o ∈ K)
    {ε φ : G → ℂ} (hε : Continuous ε) (hφ : Continuous φ) : Continuous fun g => ∫ o, ε o * φ (g * o) ∂m := by
  have h := continuous_parametric_integral_of_continuous (μ := m) (f := fun g o => ε o * φ (g * o))
    (by
      show Continuous fun p : G × G => ε p.2 * φ (p.1 * p.2)
      exact (hε.comp continuous_snd).mul (hφ.comp (continuous_fst.mul continuous_snd))) hK
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at h

theorem integral_integral_translate_swap (m ν : Measure G) [IsFiniteMeasure m] [IsFiniteMeasure ν] {S K : Set G} (hS : IsCompact S) (hK : IsCompact K)
    (hm : ∀ᵐ o ∂m, o ∈ S) (hν : ∀ᵐ o ∂ν, o ∈ K) {b ε φ : G → ℂ} (hb : Continuous b) (hε : Continuous ε) (hφ : Continuous φ) (g : G) :
    ∫ h, b h * ∫ o, ε o * φ (g * h * o) ∂ν ∂m = ∫ o, ε o * ∫ h, b h * φ (g * h * o) ∂m ∂ν := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun o => integral_congr_ae (Eventually.of_forall fun h => ?_))
    show b h * (ε o * φ (g * h * o)) = ε o * (b h * φ (g * h * o))
    ring
  · have hc : Continuous fun p : G × G => b p.1 * (ε p.2 * φ (g * p.1 * p.2)) :=
      (hb.comp continuous_fst).mul ((hε.comp continuous_snd).mul (hφ.comp ((continuous_const.mul continuous_fst).mul continuous_snd)))
    obtain ⟨C, hC⟩ := (hS.prod hK).exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm, Measure.quasiMeasurePreserving_snd.ae hν] with p h1 h2
    exact hC p ⟨h1, h2⟩

end GeneralLinearForms.Proofs₂.AdmissibilityConjugationInvariance
