import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries

namespace PadicSections.GrothendieckTeichmullerTheory

private lemma IntervalDescent.cp {I J : Type} (j : J ↪ I) {A B : Set I} (h : AreCompatibleSets A B) :
    AreCompatibleSets (j ⁻¹' A) (j ⁻¹' B) := by
  rcases h with h | h | h
  · exact Or.inl (Set.preimage_mono h)
  · exact Or.inr (Or.inl (Set.preimage_mono h))
  · exact Or.inr (Or.inr (h.preimage _))

private lemma IntervalDescent.interval_preimage {I J : Type} (j : J ↪ I) {o : I ↪ ℝ} {A : Set I} (h : Itv o A) :
    Itv (j.trans o) (j ⁻¹' A) := by
  intro i hi k hk x h1 h2
  exact h (j i) hi (j k) hk (j x) h1 h2

theorem IntervalDescent.down (H : PureBraidPremises) {I J : Type} [Finite I] (j : J ↪ I) {o : I ↪ ℝ}
    {L : List (Set I)} {a : M I} {g : Set I → G (M I)} (ht : Tor o L a g) :
    ∃ g', Tor (j.trans o) (L.map (j ⁻¹' ·)) (fg j a) g' ∧
      (∀ A, Itv o A → profinitePathMap (fg j) (g A) = g' (j ⁻¹' A)) ∧
      profinitePathMap (fg j) (multiTwist L g) = multiTwist (L.map (j ⁻¹' ·)) g' := by
  obtain ⟨hf, hl, hi⟩ := ht
  obtain ⟨g', hg', hgg⟩ := ((H.fr I o a).2.2 g hf).2.2.2.2 J j
  refine ⟨g', ⟨hg', ?_, ?_⟩, hgg, ?_⟩
  · intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hB'
    exact IntervalDescent.cp j (hl A hA B hB)
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA'
    exact IntervalDescent.interval_preimage j (hi A hA)
  · unfold multiTwist
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro A hA
    exact hgg A (hi A hA)

end PadicSections.GrothendieckTeichmullerTheory
