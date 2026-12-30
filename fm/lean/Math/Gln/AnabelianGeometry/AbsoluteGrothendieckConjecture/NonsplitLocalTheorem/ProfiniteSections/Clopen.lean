import Mathlib

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
open Set

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X]

theorem clopen_between {K O : Set X} (hK : IsClosed K) (hO : IsOpen O) (h : K ⊆ O) :
    ∃ V : Set X, IsClopen V ∧ K ⊆ V ∧ V ⊆ O := by
  have hx : ∀ x ∈ K, ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ O :=
    fun x hx => compact_exists_isClopen_in_isOpen hO (h hx)
  choose! V hV using hx
  obtain ⟨t, htK, hKt⟩ := hK.isCompact.elim_nhds_subcover V
    (fun x hx => (hV x hx).1.isOpen.mem_nhds (hV x hx).2.1)
  exact ⟨⋃ x ∈ t, V x, isClopen_biUnion_finset (fun x hx => (hV x (htK x hx)).1), hKt,
    iUnion₂_subset fun x hx => (hV x (htK x hx)).2.2⟩

theorem exists_clopen_partition_refining {ι : Type} [Finite ι] (W K : ι → Set X) (hW : ∀ i, IsClopen (W i))
    (hcov : ∀ x, ∃ i, x ∈ W i) (hK : ∀ i, IsClosed (K i)) (hKW : ∀ i, K i ⊆ W i)
    (hd : ∀ i j x, x ∈ K i → x ∈ K j → i = j) :
    ∃ P : ι → Set X, (∀ i, IsClosed (P i)) ∧ (∀ x, ∃ i, x ∈ P i) ∧
      (∀ i j x, x ∈ P i → x ∈ P j → i = j) ∧ (∀ i, P i ⊆ W i) ∧ ∀ i, K i ⊆ P i := by
  have hV : ∀ i, ∃ V : Set X, IsClopen V ∧ K i ⊆ V ∧ V ⊆ W i \ ⋃ j ∈ {j | j ≠ i}, K j := by
    intro i
    refine clopen_between (hK i) ((hW i).isOpen.sdiff
      ((Set.toFinite _).isClosed_biUnion fun j _ => hK j)) ?_
    intro x hx
    refine ⟨hKW i hx, ?_⟩
    simp only [mem_iUnion, mem_ofPred_eq, not_exists]
    intro j hj hxj
    exact hj (hd j i x hxj hx)
  choose V hVc hKV hVW using hV
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let A : ι → Set X := fun i => V i ∪ (W i \ ⋃ j, V j)
  have hA : ∀ i, IsClopen (A i) := fun i =>
    (hVc i).union ((hW i).diff (isClopen_iUnion_of_finite hVc))
  have hAW : ∀ i, A i ⊆ W i := fun i x hx => by
    rcases hx with hx | hx
    · exact (hVW i hx).1
    · exact hx.1
  let P : ι → Set X := fun i => A i \ ⋃ j ∈ {j | f j < f i}, A j
  refine ⟨P, fun i => ((hA i).diff ?_).isClosed, ?_, ?_, fun i x hx => hAW i hx.1, ?_⟩
  · exact (Set.toFinite _).isClopen_biUnion fun j _ => hA j
  · intro x
    have hex : ∃ n, ∃ i, f i = n ∧ x ∈ A i := by
      obtain ⟨i, hi⟩ := hcov x
      by_cases hv : x ∈ ⋃ j, V j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hv
        exact ⟨f j, j, rfl, Or.inl hj⟩
      · exact ⟨f i, i, rfl, Or.inr ⟨hi, hv⟩⟩
    classical
    obtain ⟨i, hi, hxi⟩ := Nat.find_spec hex
    refine ⟨i, hxi, ?_⟩
    simp only [mem_iUnion, mem_ofPred_eq, not_exists]
    intro j hj hxj
    exact Nat.find_min hex (hi ▸ hj) ⟨j, rfl, hxj⟩
  · intro i j x hi hj
    by_contra hne
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact hj.2 (mem_biUnion (x := i) h hi.1)
    · exact hne (hf h)
    · exact hi.2 (mem_biUnion (x := j) h hj.1)
  · intro i x hx
    refine ⟨Or.inl (hKV i hx), ?_⟩
    simp only [mem_iUnion, mem_ofPred_eq, not_exists]
    intro j _ hxj
    have hji : j ≠ i := by rintro rfl; omega
    rcases hxj with hxj | hxj
    · exact (hVW j hxj).2 (mem_biUnion (x := i) (Ne.symm hji) hx)
    · exact hxj.2 (mem_iUnion.2 ⟨i, hKV i hx⟩)

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
