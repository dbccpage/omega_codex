import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

private theorem adjacent_swap_val_cases {n : ℕ} (i : Fin n) (k : Fin (n + 1)) :
    (k.1 = i.1 ∧ (adjacentSwap₃ i k).1 = i.1 + 1) ∨ (k.1 = i.1 + 1 ∧ (adjacentSwap₃ i k).1 = i.1) ∨
      (k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1 ∧ (adjacentSwap₃ i k).1 = k.1) := by
  unfold adjacentSwap₃
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs with h h'
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr (Or.inl ⟨h', rfl⟩)
  · exact Or.inr (Or.inr ⟨h, h', rfl⟩)

theorem braid_permutation_holds  :
    BraidPermutationStatement := by
  intro n
  have hex : ∃ π : Br n →* PermutationsOfStrands n, ∀ i, π (PresentedGroup.of i) = adjacentSwap₃ i := by
    refine ⟨PresentedGroup.toGroup (f := adjacentSwap₃) ?_, fun i => PresentedGroup.toGroup.of _⟩
    rintro r ⟨i, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    all_goals
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      refine Equiv.ext fun k => Fin.ext ?_
      simp only [Equiv.Perm.mul_apply]
      have h6 := adjacent_swap_val_cases j (adjacentSwap₃ i (adjacentSwap₃ j k))
      have h5 := adjacent_swap_val_cases i (adjacentSwap₃ j (adjacentSwap₃ i k))
      have h4 := adjacent_swap_val_cases i (adjacentSwap₃ j k)
      have h3 := adjacent_swap_val_cases j (adjacentSwap₃ i k)
      have h2 := adjacent_swap_val_cases j k
      have h1 := adjacent_swap_val_cases i k
      omega
  exact Classical.epsilon_spec hex

end PadicSections.GrothendieckTeichmullerTheory.T
