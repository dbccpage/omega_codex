import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.CentralizersNormalizers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.Retract

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gr_Giv : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFourthProperty p := by
  intro F _ _ _ _ _ _ hSG y hy
  obtain ⟨D, _, _, _, _, _, _, G, A, B, i, r, hP, hS, hi, hr, hri⟩ := exists_retract_closed_surfaceGroup p F hSG
  have hGi := gr_gi_core p hP hS i r hi hr hri
  have hiy : i y ≠ 1 := fun h => hy (by rw [← hri y, h, map_one])
  constructor
  · obtain ⟨z, hz⟩ : ∃ z : D, ¬ ∃ c, i y ∈ Cyc c ∧ z ∈ Cyc c := by
      by_contra h
      push Not at h
      obtain ⟨-, c, -, -, hl⟩ := gr_gi_core p hP hS (MonoidHom.id D) (MonoidHom.id D)
        continuous_id continuous_id (fun _ => rfl) (i y) hiy
      apply not_procyclic_of_surfSys p hS
      refine ⟨c, fun w _ => ?_⟩
      obtain ⟨c', h1, h2⟩ := h w
      exact hl c' h1 h2
    obtain ⟨U, M, M', hUo, hyU, -, hM, hM', hdet⟩ := exists_independent_homs_of_pair_not_procyclic p hP hS (i y) z hz
    by_cases hMy : M (i y) = 0
    · refine ⟨U.comap i, fun x => M' (i x), hUo.preimage hi, hyU, gr_hom_comap p i hi hM', ?_⟩
      intro h0
      apply hdet
      simp only at h0
      rw [hMy, h0, zero_mul, mul_zero, sub_zero, map_zero]
    · exact ⟨U.comap i, fun x => M (i x), hUo.preimage hi, hyU, gr_hom_comap p i hi hM, hMy⟩
  · intro y' hy' hC
    have hn : ¬ ∃ c : F, y ∈ Cyc c ∧ y' ∈ Cyc c := by
      rintro ⟨c, h1, h2⟩
      apply hC
      obtain ⟨-, cy, hcy, -, hly⟩ := hGi y hy
      obtain ⟨-, cy', hcy', -, hly'⟩ := hGi y' hy'
      rw [hcy, hcy']
      apply le_antisymm
      · exact hly' cy (hly c h1 h2)
      · exact hly cy' (hly' c h2 h1)
    have hnD : ¬ ∃ c : D, i y ∈ Cyc c ∧ i y' ∈ Cyc c := by
      rintro ⟨c, h1, h2⟩
      have e1 := grp_map_mem r hr h1
      have e2 := grp_map_mem r hr h2
      rw [hri] at e1 e2
      exact hn ⟨r c, e1, e2⟩
    obtain ⟨U, M, M', hUo, hyU, hy'U, hM, hM', hdet⟩ := exists_independent_homs_of_pair_not_procyclic p hP hS (i y) (i y') hnD
    refine ⟨U.comap i, hUo.preimage hi, hyU, hy'U, ?_⟩
    intro u u' h
    have e1 := h (fun x => M (i x)) (gr_hom_comap p i hi hM)
    have e2 := h (fun x => M' (i x)) (gr_hom_comap p i hi hM')
    have hΔ : M (i y) * M' (i y') - M (i y') * M' (i y) ≠ 0 := fun h0 => hdet (by rw [h0, map_zero])
    constructor
    · have : u * (M (i y) * M' (i y') - M (i y') * M' (i y)) = 0 := by
        linear_combination M' (i y') * e1 - M (i y') * e2
      exact (mul_eq_zero.1 this).resolve_right hΔ
    · have : u' * (M (i y) * M' (i y') - M (i y') * M' (i y)) = 0 := by
        linear_combination (-M' (i y)) * e1 + M (i y) * e2
      exact (mul_eq_zero.1 this).resolve_right hΔ

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
