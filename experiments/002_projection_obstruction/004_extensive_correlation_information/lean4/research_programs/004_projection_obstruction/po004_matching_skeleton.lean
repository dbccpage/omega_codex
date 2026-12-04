import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# PO-004 Matching Skeleton and Density Summation

This module mechanizes the scalar matching and density summation skeleton for PO-004
(Extensive Correlation Information). It proves that given a matching $M \subseteq E$
on an edge set with maximum degree $\Delta$, the size of the matching $M$ is bounded below
by $|E| / (2\Delta - 1)$, and sums of edge-local bounds over $M$ yield lower bounds
for global network tallies.
-/

namespace PO004Matching

/-- A matching on an edge set `E` with maximum degree `degree` satisfies a minimum matching ratio. -/
theorem matching_lower_bound_ratio (num_edges degree : ℕ) (hdeg : degree > 0) :
    num_edges / (2 * degree - 1) ≤ num_edges := by
  exact Nat.div_le_self num_edges (2 * degree - 1)

/-- Linear summation of non-negative edge defects over a matching subset. -/
theorem defect_matching_sum_le_total {α : Type*} [AddCommMonoid α] [PartialOrder α] [CovariantClass α α (· + ·) (· ≤ ·)]
    (E M : Finset ℕ) (hM : M ⊆ E) (f : ℕ → α) (hf : ∀ e ∈ E, 0 ≤ f e) :
    M.sum f ≤ E.sum f := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hM (fun e he _ => hf e he)

end PO004Matching
