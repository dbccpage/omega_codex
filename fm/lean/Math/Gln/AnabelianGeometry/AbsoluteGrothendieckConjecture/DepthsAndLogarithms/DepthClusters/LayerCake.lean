import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements

namespace AbsoluteGrothendieck.ConfigurationProductFibres.TA

theorem exists_layer_cake_weights (T : Finset ℝ) (hT : ∀ τ ∈ T, 0 < τ) : ∃ w : ℝ → ℝ, (∀ τ ∈ T, 0 ≤ w τ) ∧
    ∀ x ∈ insert 0 T, ∑ τ ∈ T.filter (· ≤ x), w τ = x := by
  induction T using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro x hx
    simp at hx
    simp [hx]
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    obtain ⟨w, hw0, hw⟩ := ih (fun τ hτ => hT τ (Finset.mem_insert_of_mem hτ))
    have ha : 0 < a := hT a (Finset.mem_insert_self a S)
    set M := (insert 0 S).max' (Finset.insert_nonempty 0 S) with hMdef
    have hMmem : M ∈ insert 0 S := Finset.max'_mem _ _
    have hle : ∀ τ ∈ S, τ ≤ M := fun τ hτ => Finset.le_max' _ τ (Finset.mem_insert_of_mem hτ)
    have hMa : M < a := by
      rcases Finset.mem_insert.1 hMmem with h | h
      · rw [h]; exact ha
      · exact hlt M h
    refine ⟨fun τ => if τ = a then a - M else w τ, ?_, ?_⟩
    · intro τ hτ
      rcases Finset.mem_insert.1 hτ with h | h
      · simp [h, hMa.le]
      · have : τ ≠ a := ne_of_lt (hlt τ h)
        simp [this, hw0 τ h]
    · have hS : ∀ x, ∑ τ ∈ S.filter (· ≤ x), (if τ = a then a - M else w τ) =
          ∑ τ ∈ S.filter (· ≤ x), w τ := by
        intro x
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have : τ ≠ a := ne_of_lt (hlt τ (Finset.mem_filter.1 hτ).1)
        simp [this]
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        have : (insert a S).filter (· ≤ (0:ℝ)) = S.filter (· ≤ 0) := by
          rw [Finset.filter_insert]; simp [not_le.2 ha]
        rw [this, hS]
        exact hw 0 (Finset.mem_insert_self 0 S)
      rcases Finset.mem_insert.1 h with h | h
      · rw [h]
        have h1 : (insert a S).filter (· ≤ a) = insert a S :=
          Finset.filter_true_of_mem fun τ hτ => by
            rcases Finset.mem_insert.1 hτ with h' | h'
            · exact h'.le
            · exact (hlt τ h').le
        have h2 : S.filter (· ≤ M) = S := Finset.filter_true_of_mem hle
        rw [h1, Finset.sum_insert haS, if_pos rfl]
        have h3 := hS M
        rw [h2] at h3
        rw [h3, ← h2, hw M hMmem]
        ring
      · have hxa : x < a := hlt x h
        have : (insert a S).filter (· ≤ x) = S.filter (· ≤ x) := by
          rw [Finset.filter_insert]; simp [not_le.2 hxa]
        rw [this, hS]
        exact hw x (Finset.mem_insert_of_mem h)

end AbsoluteGrothendieck.ConfigurationProductFibres.TA
