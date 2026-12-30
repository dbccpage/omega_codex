import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.MaximumOnAffinoid

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

theorem approximationGlues_of_gaussNormOnDisc : GaussNormOnDisc → PolePartSplitting → ApproximationGlues := by
  intro hG hS p _ C _ _ _ _ _ hp S f ε hd
  have hG := gaussNormPropertiesOverField_of_gaussNormOnDisc hG p C hp
  refine ⟨⟨0, by simp [HasNoPoleOn], by simp⟩, fun A B hAB ⟨r, h1, h2⟩ => ⟨r, fun t ht => h1 t ⟨hAB ht.1, ht.2⟩, fun t ht => h2 t ⟨hAB ht.1, ht.2⟩⟩, ?_⟩
  rintro A B a c F hc ⟨r, r1, r2⟩ ⟨s, s1, s2⟩ hA hF
  have h1 : gv (r - s) a ‖c‖ ≤ ε := ratGaussNorm_le_of_dense hG hd hc F fun t ht => by
    have hA : t ∈ A ∩ S := ⟨(hF ht.1).1, ht.2⟩
    have hB : t ∈ B ∩ S := ⟨(hF ht.1).2, ht.2⟩
    have := ultrametric_norm_sub_le_of_le₆ (s2 t hB) (r2 t hA)
    rwa [(ratFunc_denom_ne_zero_and_eval_sub (r1 t hA) (s1 t hB)).2, show ev r t - ev s t = f t - ev s t - (f t - ev r t) by ring]
  obtain ⟨u, u1, u2, u3⟩ := hS p C hp a c (r - s) hc
  have ho : ∀ t ∈ DiscLessResidueDiscs a c {a}, t ∉ ball a ‖c‖ := fun t ht h =>
    (mem_ball_iff_norm.1 h).not_ge (ht.2 a (Finset.mem_singleton_self _))
  have h2 : gv (r - s - u) a ‖c‖ ≤ ε := ratGaussNorm_sub_le_of_le hG hc {a} h1 (fun t ht => u1 t (ho t ht)) fun t ht => (u3 t (ho t ht)).trans h1
  have key : ∀ t ∈ (A ∪ B ∩ ball a ‖c‖) ∩ S, (r - u).denom.eval t ≠ 0 ∧ ‖f t - ev (r - u) t‖ ≤ ε := by
    rintro t ⟨ht | ht, hs⟩
    · have hn : t ∉ ball a ‖c‖ := Set.disjoint_left.1 hA ht
      have h3 := ratFunc_denom_ne_zero_and_eval_sub (r1 t ⟨ht, hs⟩) (u1 t hn)
      refine ⟨h3.1, ?_⟩
      rw [h3.2, ← sub_add]
      exact ultrametric_norm_add_le_of_le₈ (r2 t ⟨ht, hs⟩) ((u3 t hn).trans h1)
    · have h3 := ratFunc_denom_ne_zero_and_eval_add (s1 t ⟨ht.1, hs⟩) (u2 t ht.2)
      rw [show s + (r - s - u) = r - u by ring] at h3
      refine ⟨h3.1, ?_⟩
      rw [h3.2, ← sub_sub]
      exact ultrametric_norm_sub_le_of_le₆ (s2 t ⟨ht.1, hs⟩) ((((hG a c hc).2 _).2 u2 t ht.2).trans h2)
  exact ⟨r - u, fun t ht => (key t ht).1, fun t ht => (key t ht).2⟩

end ProPGrothendieck.SurfaceActionLimitTower.A
