import Mathlib

open Filter Complex MeasureTheory Set
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinIntegrationByParts₂

theorem core {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (ν : Measure G) [ν.IsMulLeftInvariant] [SFinite ν] (u : ℝ → G) (hu : Continuous u) (h Dh : G → ℂ)
    (hc : Continuous Dh) (hd : ∀ t s, HasDerivAt (fun r => h (t * u r)) (Dh (t * u s)) s)
    (hi : Integrable h ν) (hDi : Integrable Dh ν) : ∫ t, Dh t ∂ν = 0 := by
  have h1 : ∀ t, ∫ s in (0:ℝ)..1, Dh (t * u s) = h (t * u 1) - h (t * u 0) := fun t =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd t s)
      ((hc.comp (continuous_const.mul hu)).intervalIntegrable _ _)
  have h2 : ∫ t, (h (t * u 1) - h (t * u 0)) ∂ν = 0 := by
    rw [integral_sub (hi.comp_mul_right _) (hi.comp_mul_right _), integral_mul_right_eq_self,
      integral_mul_right_eq_self, sub_self]
  have hint : Integrable (Function.uncurry fun (t : G) (s : ℝ) => Dh (t * u s)) (ν.prod (volume.restrict (Ioc 0 1))) := by
    rw [integrable_prod_iff']
    · refine ⟨ae_of_all _ fun s => hDi.comp_mul_right (u s), ?_⟩
      have : (fun s => ∫ t, ‖Function.uncurry (fun (t : G) (s : ℝ) => Dh (t * u s)) (t, s)‖ ∂ν) = fun _ => ∫ t, ‖Dh t‖ ∂ν := by
        funext s; exact integral_mul_right_eq_self (fun t => ‖Dh t‖) (u s)
      rw [this]; exact integrable_const _
    · exact (hc.comp (continuous_fst.mul (hu.comp continuous_snd))).aestronglyMeasurable
  have h3 := integral_integral_swap hint
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at h1
  simp_rw [← h1] at h2
  rw [h3] at h2
  simp_rw [integral_mul_right_eq_self (fun t => Dh t)] at h2
  simpa using h2

end GeneralLinearForms.Proofs₂.MellinIntegrationByParts₂
