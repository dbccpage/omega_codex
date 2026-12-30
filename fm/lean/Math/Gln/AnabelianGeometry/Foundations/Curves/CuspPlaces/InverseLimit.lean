import Mathlib

namespace PadicSections
namespace G

open Classical in
theorem exists_set_inter_mem_of_directed_finite {X J : Type} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    (D : J → Set X) (hD : Monotone D) (F : J → Set (Set X)) (hF : ∀ j, (F j).Finite ∧ (F j).Nonempty)
    (hc : ∀ j j', j ≤ j' → ∀ P ∈ F j', P ∩ D j ∈ F j) :
    ∃ Y : Set X, ∀ j, Y ∩ D j ∈ F j := by
  let tr : (X → Bool) → Set X := fun f => {x | f x = true}
  let C : J → Set (X → Bool) := fun j => {f | tr f ∩ D j ∈ F j}
  have hclosed : ∀ j, IsClosed (C j) := by
    intro j
    have e : C j = ⋃ P ∈ F j, {f : X → Bool | tr f ∩ D j = P ∩ D j} ∩ {_f | P ∩ D j ∈ F j} := by
      ext f
      simp only [C, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h
        exact ⟨_, h, by rw [Set.inter_assoc, Set.inter_self], by rw [Set.inter_assoc, Set.inter_self]; exact h⟩
      · rintro ⟨P, _, h1, h2⟩; rw [h1]; exact h2
    rw [e]
    refine (hF j).1.isClosed_biUnion fun P _ => IsClosed.inter ?_ isClosed_const
    have e2 : {f : X → Bool | tr f ∩ D j = P ∩ D j} =
        ⋂ x ∈ D j, {f : X → Bool | f x = decide (x ∈ P)} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, tr]
      constructor
      · intro h x hx
        have := congrArg (fun s => x ∈ s) h
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hx, and_true, eq_iff_iff] at this
        by_cases hxP : x ∈ P
        · simp [this.2 hxP, hxP]
        · simp only [hxP, decide_false]
          cases hfx : f x
          · rfl
          · exact absurd (this.1 hfx) hxP
      · intro h
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          have := h x h2
          rw [h1] at this
          exact ⟨by simpa using this.symm, h2⟩
        · rintro ⟨h1, h2⟩
          rw [h x h2]; exact ⟨by simpa using h1, h2⟩
    rw [e2]
    exact isClosed_biInter fun x _ => isClosed_eq (continuous_apply x) continuous_const
  have hne : ∀ j, (C j).Nonempty := by
    intro j
    obtain ⟨P, hP⟩ := (hF j).2
    refine ⟨fun x => decide (x ∈ P), ?_⟩
    have : tr (fun x => decide (x ∈ P)) = P := by ext x; simp [tr]
    simp only [C, Set.mem_ofPred_eq, this]
    exact hc j j le_rfl P hP
  have hmono : ∀ j m, j ≤ m → C m ⊆ C j := by
    intro j m hjm f hf
    simp only [C, Set.mem_ofPred_eq] at hf ⊢
    have := hc j m hjm _ hf
    rwa [Set.inter_assoc, Set.inter_eq_right.mpr (hD hjm)] at this
  have hdir : Directed (· ⊇ ·) C := by
    intro j j'
    obtain ⟨m, hjm, hj'm⟩ := directed_of (· ≤ ·) j j'
    exact ⟨m, hmono j m hjm, hmono j' m hj'm⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun j => (hclosed j).isCompact) hclosed
  refine ⟨tr f, fun j => ?_⟩
  have := Set.mem_iInter.mp hf j
  exact this

end G
end PadicSections
