import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.InfinitelyManyClasses

theorem inf_classes {M : Type} [AddCommGroup M] (Λ : AddSubgroup M) (G : Set M)
    (hnew : ∀ L : List M, (∀ x ∈ L, x ∈ G) → ∃ X ∈ G, ∀ x ∈ L, X - x ∉ Λ) :
    ∃ R : Set M, R ⊆ G ∧ R.Infinite ∧ ∀ X ∈ R, ∀ X' ∈ R, X - X' ∈ Λ → X = X' := by
  let S := {L : List M // ∀ x ∈ L, x ∈ G}
  let st : S → M := fun L => (hnew L.1 L.2).choose
  have hst : ∀ L : S, st L ∈ G ∧ ∀ x ∈ L.1, st L - x ∉ Λ := fun L => (hnew L.1 L.2).choose_spec
  let nxt : S → S := fun L => ⟨L.1 ++ [st L], by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact L.2 x h
    · rw [List.mem_singleton] at h; rw [h]; exact (hst L).1⟩
  let Ls : ℕ → S := fun n => Nat.rec ⟨[], by simp⟩ (fun _ L => nxt L) n
  have hLs : ∀ n, Ls (n + 1) = nxt (Ls n) := fun n => rfl
  let seq : ℕ → M := fun n => st (Ls n)
  have hmem : ∀ n m, m < n → seq m ∈ (Ls n).1 := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      rw [hLs]
      show seq m ∈ (Ls n).1 ++ [st (Ls n)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | h
      · exact List.mem_append_left _ (ih m h)
      · rw [h]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hsep : ∀ m n, m < n → seq n - seq m ∉ Λ := fun m n h => (hst (Ls n)).2 _ (hmem n m h)
  have hinj : Function.Injective seq := by
    intro m n h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hsep m n h' (by rw [h, sub_self]; exact Λ.zero_mem)
    · exact hsep n m h' (by rw [h, sub_self]; exact Λ.zero_mem)
  refine ⟨Set.range seq, ?_, Set.infinite_range_of_injective hinj, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (hst (Ls n)).1
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
    by_contra hne
    have hmn : m ≠ n := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne hmn with h' | h'
    · exact hsep m n h' (by rw [← neg_sub]; exact Λ.neg_mem h)
    · exact hsep n m h' h

end PadicSections.G.InfinitelyManyClasses
