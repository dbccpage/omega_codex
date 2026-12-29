import Aleph.«0.0.0.0.2.Relation»

/-!
# Aleph.Relation.ClassicalCriterionInfimum — classical finite nested infimum

AuthorityEffect: None.

Isolated from `Aleph.«0.0.0.0.2.Relation»` so that the core relational
interface stays free of `Classical.choice`. For a fixed finite candidate list
and a nested sequence of predicates (`CriterionRefines P (n + 1) n`), if every
stage has a survivor, classical reasoning supplies a survivor of all stages.
This is the classical finite-intersection-property (FIP) compactness lemma on
a fixed finite candidate list. No stopping-time bound is produced.

Terms: `Classical.byContradiction` and `Classical.not_forall` (via `classical`).
-/

set_option autoImplicit false

namespace Aleph.Relation

universe v

/-- Classically, nonempty survival at each stage on a fixed finite list
supplies a survivor of all nested stages. The proof gives no stopping-time bound. -/
theorem finite_nested_attains_infCriterion {R : Type v}
    (candidates : List R) {P : Nat → R → Prop}
    (step : ∀ n, CriterionRefines P (n + 1) n)
    (stage : ∀ n, Attainable (· ∈ candidates) (P n)) :
    Attainable (· ∈ candidates) (infCriterion P) := by
  classical
  apply Classical.byContradiction
  intro absent
  have eventual_failure : ∀ x ∈ candidates, ∃ n, ¬ P n x := by
    intro x hx
    exact Classical.not_forall.mp (fun hall => absent ⟨x, hx, hall⟩)
  have uniform_failure (xs : List R) (bad : ∀ x ∈ xs, ∃ n, ¬ P n x) :
      ∃ n, ∀ x ∈ xs, ¬ P n x := by
    induction xs with
    | nil => exact ⟨0, fun _ hx => nomatch hx⟩
    | cons x xs ih =>
      obtain ⟨m, hm⟩ := bad x List.mem_cons_self
      obtain ⟨n, hn⟩ := ih (fun y hy => bad y (List.mem_cons_of_mem x hy))
      refine ⟨max m n, fun y hy hP => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hm (criterionRefines_of_succ step (Nat.le_max_left ..) y hP)
      · exact hn y hy (criterionRefines_of_succ step (Nat.le_max_right ..) y hP)
  obtain ⟨n, hn⟩ := uniform_failure candidates eventual_failure
  obtain ⟨x, hx, hP⟩ := stage n
  exact hn x hx hP

#print axioms finite_nested_attains_infCriterion

end Aleph.Relation

