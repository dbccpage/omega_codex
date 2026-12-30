import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.AnabelianGeometry.RiemannExistence.Analysis.RemovableSingularities

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem eq_poly (S : Set ℂ) (hS : S.Finite) (c : ℂ → ℂ) (hc : DifferentiableOn ℂ c Sᶜ)
    (hb : ∀ s ∈ S, ∃ ε > 0, ∃ B : ℝ, ∀ z ∈ ball s ε \ S, ‖c z‖ ≤ B)
    (M : ℕ) (C : ℝ) (hg : ∀ z ∉ S, ‖c z‖ ≤ C * (1 + ‖z‖) ^ M) :
    ∃ P : Polynomial ℂ, ∀ z ∉ S, c z = P.eval z := by
  obtain ⟨F, hF, hFc⟩ := P1poly_remove hS.toFinset c (by simpa using hc) (by simpa using hb)
  have hFg : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ M := by
    have hK : IsClosed {z : ℂ | ‖F z‖ ≤ C * (1 + ‖z‖) ^ M} :=
      isClosed_le hF.continuous.norm
        (continuous_const.mul ((continuous_const.add continuous_norm).pow M))
    have hd : Dense (Sᶜ) := by
      rw [Set.compl_eq_univ_sdiff]; exact dense_univ.sdiff_finite hS
    have hsub : Sᶜ ⊆ {z : ℂ | ‖F z‖ ≤ C * (1 + ‖z‖) ^ M} := by
      intro z hz
      show ‖F z‖ ≤ _
      rw [hFc z (by simpa using hz)]
      exact hg z hz
    intro z
    have hz : z ∈ closure (Sᶜ) := by rw [hd.closure_eq]; trivial
    exact closure_minimal hsub hK hz
  obtain ⟨P, hP⟩ := P1poly_liouville M F C hF hFg
  exact ⟨P, fun z hz => by rw [← hFc z (by simpa using hz), hP z]⟩

end NonPolarizableAndCovers

end
