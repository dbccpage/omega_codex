import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.RelationUniqueness

open Filter Complex Multiset
open scoped Classical

namespace GeneralLinearForms.Proofs₂.CayleyShiftComparison

theorem main : GeneralLinearForms.CayleyRelation.ReflectedShiftsDetermineMultiset := by
  intro m m' h
  have e1 : ∀ (z : ℂ) (n : Multiset ℂ), count (1 - z) (n.map (1 - ·)) = count z n := fun z n =>
    Multiset.count_map_eq_count' (fun x : ℂ => 1 - x) n sub_right_injective z
  have e2 : ∀ (z : ℂ) (n : Multiset ℂ), count (1 - z) (n.map (2 - ·)) = count (z + 1) n := by
    intro z n
    have := Multiset.count_map_eq_count' (fun x : ℂ => 2 - x) n sub_right_injective (z + 1)
    rwa [show (2 : ℂ) - (z + 1) = 1 - z by ring] at this
  have key : ∀ z, count z m + count (z + 1) m = count z m' + count (z + 1) m' := by
    intro z
    have := congrArg (count (1 - z)) h
    rwa [count_add, count_add, e1, e2, e1, e2] at this
  ext a
  by_contra hne
  have hd : ∀ j : ℕ, count (a + j) m ≠ count (a + j) m' := by
    intro j
    induction j with
    | zero => simpa using hne
    | succ j ih =>
      have := key (a + j)
      rw [show a + ((j + 1 : ℕ) : ℂ) = a + j + 1 by push_cast; ring]
      omega
  have hmem : ∀ j : ℕ, a + (j : ℂ) ∈ ((m + m').toFinset : Set ℂ) := by
    intro j
    by_contra hn
    simp only [Finset.mem_coe, mem_toFinset, mem_add, not_or] at hn
    exact hd j (by rw [count_eq_zero_of_notMem hn.1, count_eq_zero_of_notMem hn.2])
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => a + (j : ℂ)) ?_ hmem
    (Finset.finite_toSet _)
  intro i j hij
  simpa using hij

end GeneralLinearForms.Proofs₂.CayleyShiftComparison
