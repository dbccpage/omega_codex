import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.DiscEigenvalues

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

universe u v w

theorem rungeDiscUnion_proof (K : Type u) [NontriviallyNormedField K] : rungeDiscUnion.{u, v, w} K := by
  intro _ ι _ _ γ μ hμ hdisj
  refine ⟨exists_polynomial_approx_disc_idempotent γ hμ hdisj, exists_polynomial_discGaussNorm_sub_le γ hμ hdisj, ?_⟩
  intro V _ _ _ na hA
  obtain ⟨C0, hC0⟩ := hA
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hAct : ∀ (P : K[X]) (M : ℝ), 0 ≤ M → (∀ j, discGaussNorm (γ j) μ P ≤ M) →
      ‖aeval na P‖ ≤ C * M := fun P M hM h =>
    (hC0 P M h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
  choose E hE using exists_polynomial_approx_disc_idempotent γ hμ hdisj
  have hlim : ∀ i, ∃ a, Tendsto (fun k => aeval na (E i k)) atTop (𝓝 a) := fun i =>
    cauchySeq_tendsto_of_complete (cauchySeq_aeval_approx_idempotent hμ hC hAct hE i)
  choose e he using hlim
  refine ⟨e, fun i => ⟨E i, he i⟩, discIdempotent_mul_discIdempotent hμ hC hAct hE he, sum_discIdempotent_eq_one hμ hC hAct hE he,
    fun i => ?_, discIdempotent_apply_mem_of_isClosed hμ hC hAct hE he, fun i v => ⟨fun h s hs =>
      range_mp hμ hC hAct hE he i v h s hs, range_mpr hμ hdisj hC hAct hE he i v⟩,
    exists_norm_eigenvalue_sub_center_le hμ hC hAct hE he⟩
  have := discIdempotent_mul_aeval_comm hμ hC hAct hE he i X
  rwa [aeval_X] at this

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
