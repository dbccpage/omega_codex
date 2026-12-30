import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Basic

namespace Science.SwanConductor

theorem prod_zpow_right {G ι : Type*} [CommGroupWithZero G] (s : Finset ι) (n : ι → ℤ) {a : G} (ha : a ≠ 0) :
    ∏ i ∈ s, a ^ n i = a ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

end Science.SwanConductor
