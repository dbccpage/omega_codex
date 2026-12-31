import Mathlib

namespace PadicSections
namespace G
namespace MarkedLineValuations

open IntermediateField

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem relfinrank_adjoin_eq_finrank_adjoin (S : L) (T : Set L) (hT : S ∈ T) :
    (adjoin k {S}).relfinrank (adjoin k T) = Module.finrank (adjoin k {S}) (adjoin (adjoin k {S}) T) := by
  have h : adjoin k {S} ≤ adjoin k T := adjoin_simple_le_iff.2 (subset_adjoin _ _ hT)
  rw [relfinrank_eq_finrank_of_le h, extendScalars_adjoin h]

theorem relfinrank_adjoin_triple_le_mul (S u v : L) : (adjoin k {S}).relfinrank (adjoin k {S, u, v}) ≤
    (adjoin k {S}).relfinrank (adjoin k {S, u}) * (adjoin k {S}).relfinrank (adjoin k {S, v}) := by
  rw [relfinrank_adjoin_eq_finrank_adjoin S _ (by simp), relfinrank_adjoin_eq_finrank_adjoin S _ (by simp), relfinrank_adjoin_eq_finrank_adjoin S _ (by simp)]
  have : adjoin (adjoin k {S}) ({S, u, v} : Set L) = adjoin _ {S, u} ⊔ adjoin _ {S, v} := by
    rw [← adjoin_union]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [this]; exact finrank_sup_le _ _

theorem relfinrank_adjoin_pair_pos (S u : L) (hu : IsAlgebraic (adjoin k {S}) u) :
    0 < (adjoin k {S}).relfinrank (adjoin k {S, u}) := by
  rw [relfinrank_adjoin_eq_finrank_adjoin S _ (by simp)]
  have : FiniteDimensional (adjoin k {S}) (adjoin (adjoin k {S}) ({S, u} : Set L)) := by
    refine finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | hx
    · exact isIntegral_algebraMap (x := (⟨x, mem_adjoin_simple_self k x⟩ : adjoin k {x}))
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hu.isIntegral
  exact Module.finrank_pos

theorem adjoin_left_le_adjoin_pair {S u : L} : adjoin k {S} ≤ adjoin k {S, u} :=
  adjoin_simple_le_iff.2 (subset_adjoin _ _ (by simp))

theorem adjoin_pair_le_adjoin_triple {S u v : L} : adjoin k {S, u} ≤ adjoin k {S, u, v} :=
  adjoin.mono _ _ _ (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)

theorem adjoin_right_le_adjoin_pair {S u : L} : adjoin k {u} ≤ adjoin k {S, u} :=
  adjoin_simple_le_iff.2 (subset_adjoin _ _ (by simp))

theorem relfinrank_adjoin_triple_le (S u v : L) (hu : IsAlgebraic (adjoin k {S}) u) :
    (adjoin k {S, u}).relfinrank (adjoin k {S, u, v}) ≤ (adjoin k {S}).relfinrank (adjoin k {S, v}) := by
  have e := relfinrank_mul_relfinrank (adjoin_left_le_adjoin_pair (k := k) (S := S) (u := u)) (adjoin_pair_le_adjoin_triple (k := k) (S := S) (u := u) (v := v))
  have h := relfinrank_adjoin_triple_le_mul (k := k) S u v
  have hp := relfinrank_adjoin_pair_pos (k := k) S u hu
  rw [← e] at h
  exact Nat.le_of_mul_le_mul_left h hp

theorem relfinrank_adjoin_triple_le_mul_of_isAlgebraic (S u v : L) (hu : IsAlgebraic (adjoin k {S}) u) :
    (adjoin k {u}).relfinrank (adjoin k {S, u, v}) ≤
      (adjoin k {u}).relfinrank (adjoin k {S, u}) * (adjoin k {S}).relfinrank (adjoin k {S, v}) := by
  rw [← relfinrank_mul_relfinrank (adjoin_right_le_adjoin_pair (k := k) (S := S) (u := u)) (adjoin_pair_le_adjoin_triple (k := k) (S := S) (u := u) (v := v))]
  exact Nat.mul_le_mul_left _ (relfinrank_adjoin_triple_le S u v hu)

theorem adjoin_triple_swap (S u v : L) : adjoin k ({S, u, v} : Set L) = adjoin k {S, v, u} := by
  congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

end

end MarkedLineValuations
end G
end PadicSections
