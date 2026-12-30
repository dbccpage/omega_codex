import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.LinePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
theorem properRingLawsAndGerms_holds : ProperRingLawsAndGerms := by
  intro p _ Y _ O _ _ _ _
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans rw_p1)
  refine ⟨fun u => Algebra.subset_adjoin fun l hl => growth_zero_eval hl u, fun l hl => ⟨fun _ => wt_zero_of_mem_la hl, fun θ φ h => ⟨fun _ _ h' => ⟨growth_mul₂ h h', growth_add_of_le h h'⟩, growth_neg_comp_inv hl h, fun ζ t => ⟨?_, fun f g => ⟨?_, ?_, ?_⟩⟩⟩⟩⟩
  · obtain ⟨_, _, _, _, -, g⟩ := exists_isGermAt_sum_exp_mul hl h t 0
    exact ⟨_, g, fun _ g' => gj_unique hl g' g⟩
  · refine Subring.subset_closure fun R => ?_
    obtain ⟨s, a, f', M, b, g'⟩ := exists_isGermAt_sum_exp_mul hl h t R
    exact ⟨s, a, f', M, b, gj_unique hl g g'⟩
  · rw [g.2 0 ζ (by rwa [norm_zero]) (by simp), mp_at_zero]
  · rintro φ' f' ⟨⟨M', b'⟩, g'⟩
    obtain ⟨⟨M, b⟩, g⟩ := g
    exact ⟨⟨⟨_, series_bounded_add p0.le (series_bounded_mono b p0.le le_rfl (le_max_left _ _)) (series_bounded_mono b' p0.le le_rfl (le_max_right _ _))⟩,
      fun z ψ hz e => by rw [Pi.add_apply, g z ψ hz e, g' z ψ hz e, mp_add b b' hz]⟩,
      ⟨_, series_bounded_mul p0.le b b'⟩, fun z ψ hz e => by rw [Pi.mul_apply, g z ψ hz e, g' z ψ hz e, mp_mul b b' hz]⟩
end ProPGrothendieck.HyperbolicCurves
