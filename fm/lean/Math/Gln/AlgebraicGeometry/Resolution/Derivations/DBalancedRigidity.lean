import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Hironaka

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
  (I : X.IdealSheafData) (m : ℕ)

theorem orderAt_eq_zero_or_le_orderAt_of_isDBalanced
    (h : IsDBalanced k p I m) (x : X) :
    orderAt I x = 0 ∨ (m : ℕ∞) ≤ orderAt I x := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · right
    simp
  have hm1 : 1 ≤ m := hpos
  by_cases h0 : orderAt I x = 0
  · exact Or.inl h0
  right
  have hlt : m - 1 < m := by omega
  have hle : derivIdealSheafIter k p (m - 1) I ^ m ≤ I ^ (m - (m - 1)) :=
    IsDBalanced.pow_le k p h hlt
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one] at hle
  have hord : orderAt I x ≤ orderAt (derivIdealSheafIter k p (m - 1) I ^ m) x :=
    orderAt_le_of_le hle x
  rw [orderAt_pow k p (derivIdealSheafIter k p (m - 1) I) m x] at hord
  have hne : orderAt (derivIdealSheafIter k p (m - 1) I) x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hord
    exact h0 (le_antisymm hord (by exact zero_le))
  have hmem : x ∈ (derivIdealSheafIter k p (m - 1) I).support := by
    by_contra hc
    exact hne ((orderAt_eq_zero_iff_not_mem_support _ x).mpr hc)
  have heq := support_derivIdealSheafIter_eq_coSupport k p I hm1
  have hx : x ∈ coSupport I m := by
    rw [← heq]
    exact hmem
  exact (mem_coSupport_iff I m x).mp hx

theorem coSupport_eq_coSupport_one_of_isDBalanced
    (h : IsDBalanced k p I m) (hm : 1 ≤ m) :
    coSupport I m = coSupport I 1 := by
  apply Set.Subset.antisymm
  · exact coSupport_subset_coSupport_of_le I hm
  · intro x hx
    rw [mem_coSupport_iff] at hx ⊢
    rcases orderAt_eq_zero_or_le_orderAt_of_isDBalanced k p I m h x with h0 | h0
    · rw [h0] at hx
      simp at hx
    · exact h0

theorem coSupport_eq_support_of_isDBalanced
    (h : IsDBalanced k p I m) (hm : 1 ≤ m) :
    coSupport I m = (I.support : Set X) := by
  ext x
  rw [mem_coSupport_iff]
  constructor
  · intro hx
    have h1 : (1 : ℕ∞) ≤ orderAt I x := le_trans (by exact_mod_cast hm) hx
    exact (one_le_orderAt_iff_mem_support I x).mp h1
  · intro hx
    have hx' : x ∈ I.support := hx
    have hne : orderAt I x ≠ 0 := fun h0 =>
      (orderAt_eq_zero_iff_not_mem_support I x).mp h0 hx'
    rcases orderAt_eq_zero_or_le_orderAt_of_isDBalanced k p I m h x with h0 | h0
    · exact absurd h0 hne
    · exact h0

theorem le_orderAt_of_isDBalanced_of_mem_support
    (h : IsDBalanced k p I m) {x : X} (hx : x ∈ I.support) :
    (m : ℕ∞) ≤ orderAt I x := by
  rcases orderAt_eq_zero_or_le_orderAt_of_isDBalanced k p I m h x with h0 | h0
  · exact absurd ((orderAt_eq_zero_iff_not_mem_support I x).mp h0) (by exact fun hc => hc hx)
  · exact h0

theorem mem_coSupport_of_isDBalanced_of_mem_support
    (h : IsDBalanced k p I m) {x : X} (hx : x ∈ I.support) :
    x ∈ coSupport I m :=
  (mem_coSupport_iff I m x).mpr (le_orderAt_of_isDBalanced_of_mem_support k p I m h hx)

theorem support_subset_coSupport_of_isDBalanced
    (h : IsDBalanced k p I m) :
    (I.support : Set X) ⊆ coSupport I m :=
  fun _ hx => mem_coSupport_of_isDBalanced_of_mem_support k p I m h hx

end Hironaka
