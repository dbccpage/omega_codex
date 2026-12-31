import Mathlib

namespace PadicSections
namespace G

open MulAction

open Classical in
theorem card_stabilizer_eq_of_cyclic_counts {G : Type} [Group G] (K : Subgroup G) [K.FiniteIndex]
    (Q Q' : Type) [MulAction G Q] [MulAction G Q'] [Fintype Q] [Fintype Q']
    (hc : ∀ q : Q, ∃ x, stabilizer G q = Subgroup.closure {x} ⊔ K)
    (hc' : ∀ q : Q', ∃ x, stabilizer G q = Subgroup.closure {x} ⊔ K)
    (hN : ∀ x : G, x ∉ K → Nat.card {q : Q // Subgroup.closure {x} ⊔ K ≤ stabilizer G q} =
      Nat.card {q : Q' // Subgroup.closure {x} ⊔ K ≤ stabilizer G q}) :
    ∀ C : Subgroup G, C ≠ K → K ≤ C →
      (Finset.univ.filter fun q : Q => stabilizer G q = C).card =
        (Finset.univ.filter fun q : Q' => stabilizer G q = C).card := by
  classical
  let T : Finset (Subgroup G) :=
    Finset.univ.image (fun q : Q => stabilizer G q) ∪ Finset.univ.image (fun q : Q' => stabilizer G q)
  have exists_place_above₆ : ∀ C : Subgroup G,
      (Finset.univ.filter fun q : Q => C ≤ stabilizer G q).card =
        ∑ D ∈ T.filter (C ≤ ·), (Finset.univ.filter fun q : Q => stabilizer G q = D).card := by
    intro C
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Q => stabilizer G q) (t := T.filter (C ≤ ·))]
    · refine Finset.sum_congr rfl fun D hD => ?_
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ (Finset.mem_filter.1 hD).2, h⟩
    · intro q hq
      exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)),
        (Finset.mem_filter.1 hq).2⟩
  have hfib' : ∀ C : Subgroup G,
      (Finset.univ.filter fun q : Q' => C ≤ stabilizer G q).card =
        ∑ D ∈ T.filter (C ≤ ·), (Finset.univ.filter fun q : Q' => stabilizer G q = D).card := by
    intro C
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Q' => stabilizer G q) (t := T.filter (C ≤ ·))]
    · refine Finset.sum_congr rfl fun D hD => ?_
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ (Finset.mem_filter.1 hD).2, h⟩
    · intro q hq
      exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)),
        (Finset.mem_filter.1 hq).2⟩
  have key : ∀ m, ∀ C : Subgroup G, C.index = m → C ≠ K → K ≤ C →
      (Finset.univ.filter fun q : Q => stabilizer G q = C).card =
        (Finset.univ.filter fun q : Q' => stabilizer G q = C).card := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro C hCm hCK hKC
      by_cases hCT : C ∈ T
      · obtain ⟨x, hx⟩ : ∃ x, C = Subgroup.closure {x} ⊔ K := by
          rcases Finset.mem_union.1 hCT with h | h
          · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h; exact hc q
          · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h; exact hc' q
        have hxK : x ∉ K := by
          intro hxK
          apply hCK
          rw [hx]
          exact sup_eq_right.2 ((Subgroup.closure_le K).2 (Set.singleton_subset_iff.2 hxK))
        have hN1 := hN x hxK
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
          Fintype.card_subtype, ← hx, exists_place_above₆ C, hfib' C] at hN1
        have hsplit : T.filter (C ≤ ·) = insert C (T.filter (C < ·)) := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hD, hCD⟩
            by_cases h : D = C
            · exact Or.inl h
            · exact Or.inr ⟨hD, lt_of_le_of_ne hCD (Ne.symm h)⟩
          · rintro (rfl | ⟨hD, hCD⟩)
            · exact ⟨hCT, le_rfl⟩
            · exact ⟨hD, hCD.le⟩
        have hnot : C ∉ T.filter (C < ·) := by simp
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot] at hN1
        have hrest : ∑ D ∈ T.filter (C < ·), (Finset.univ.filter fun q : Q => stabilizer G q = D).card =
            ∑ D ∈ T.filter (C < ·), (Finset.univ.filter fun q : Q' => stabilizer G q = D).card := by
          refine Finset.sum_congr rfl fun D hD => ?_
          have hCD := (Finset.mem_filter.1 hD).2
          haveI : C.FiniteIndex := Subgroup.finiteIndex_of_le hKC
          exact ih D.index (hCm ▸ Subgroup.index_strictAnti hCD) D rfl
            (fun h => by rw [h] at hCD; exact absurd (lt_of_le_of_lt hKC hCD) (lt_irrefl _))
            (hKC.trans hCD.le)
        omega
      · have h1 : (Finset.univ.filter fun q : Q => stabilizer G q = C) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q _ hq
          exact hCT (Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, Finset.mem_univ q, hq⟩))
        have h2 : (Finset.univ.filter fun q : Q' => stabilizer G q = C) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q _ hq
          exact hCT (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_univ q, hq⟩))
        rw [h1, h2, Finset.card_empty, Finset.card_empty]
  intro C hCK hKC
  exact key C.index C rfl hCK hKC

end G
end PadicSections
