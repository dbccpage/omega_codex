import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Defs
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace W
variable {Λ : Set (WeightLattice n)} (A : ∀ ν i, ν ∈ Λ → (∀ j ≠ i, ν + e1 j ∈ Λ) → ν + e1 i ∈ Λ)
include A
theorem iter (i : Fin n) (m : ℕ) (μ : WeightLattice n) (h : ∀ ν : WeightLattice n, ν i = μ i - m → (∀ j ≠ i, μ j ≤ ν j ∧ ν j ≤ μ j + m) → ν ∈ Λ) : μ ∈ Λ := by
  induction m generalizing μ with
  | zero => exact h μ (by simp) (by simp)
  | succ m ih =>
    rw [← sub_add_cancel μ (e1 i)]
    refine A _ i (ih _ fun ν a b => h ν ?_ fun j e => ?_) fun k l => ih _ fun ν a b => h ν ?_ fun j e => ?_
    · simp [e1] at a; omega
    · have := b j e; simp [e1, e] at this; omega
    · simp [e1, l.symm] at a; omega
    · have := b j e; simp only [e1, Pi.add_apply, Pi.sub_apply, Pi.single_apply, e, if_false] at this; split_ifs at this <;> omega
theorem holes (I : Finset (Fin n)) (D : ℕ) (h : ∀ a : WeightLattice n, (∀ i ∈ I, ∀ j ∈ I, i ≠ j → D ≤ |a i - a j|) → a ∈ Λ) (a : WeightLattice n) : a ∈ Λ := by
  induction I using Finset.induction_on generalizing D with
  | empty => exact h a (by simp)
  | insert i I n ih =>
    refine ih (6 * D) fun μ s => ?_
    have k : ∀ ν : WeightLattice _, (∀ j ∈ I, D ≤ |ν i - ν j|) → (∀ j ≠ i, μ j ≤ ν j ∧ ν j ≤ μ j + (2 * D : ℕ)) → ν ∈ Λ := fun ν x y => h ν fun p u q v e => by
      rcases Finset.mem_insert.1 u with rfl | u' <;> rcases Finset.mem_insert.1 v with rfl | v'
      · exact absurd rfl e
      · exact x q v'
      · exact abs_sub_comm (ν _) _ ▸ x p u'
      · have := s p u' q v' e
        have := y p fun l => n (l ▸ u')
        have := y q fun l => n (l ▸ v')
        simp only [le_abs] at *; omega
    by_cases c : ∀ j ∈ I, D ≤ |μ i - μ j|
    · exact k μ c fun _ _ => by omega
    · push Not at c
      obtain ⟨l, u, c⟩ := c
      refine iter A i (2 * D) μ fun ν x y => k ν (fun j v => ?_) y
      have := y j fun e => n (e ▸ v)
      by_cases e : j = l
      · subst e; simp only [le_abs, abs_lt] at *; omega
      · have := s j v l u e
        simp only [le_abs, abs_lt] at *; omega
end W
theorem hole : BasedRingHoleCase := fun n S g h A a => W.holes A Finset.univ g.natAbs (fun a s => h (Tuple.sort (-a)) fun i j e => by
  have := Tuple.monotone_sort (-a) e.le
  have := s _ (Finset.mem_univ _) _ (Finset.mem_univ _) ((Tuple.sort (-a)).injective.ne e.ne)
  simp only [Function.comp_apply, Pi.neg_apply, le_abs] at *; omega) a
end UnramifiedPlaces.BasedRingRigidity
