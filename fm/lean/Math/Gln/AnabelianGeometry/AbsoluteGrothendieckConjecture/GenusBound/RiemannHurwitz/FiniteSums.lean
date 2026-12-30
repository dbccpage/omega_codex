import Mathlib

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂

theorem finsum_mem_sub_one {α : Type} (S : Set α) (hS : S.Finite) (f : α → ℤ) (d : ℤ) (h : ∑ᶠ a ∈ S, f a = d) :
    ∑ᶠ a ∈ S, (f a - 1) = d - S.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS] at h ⊢
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Set.ncard_eq_toFinset_card S hS, nsmul_eq_mul, mul_one]

theorem forall_eq_one_of_finsum_eq_ncard {α : Type} (S : Set α) (hS : S.Finite) (f : α → ℤ) (h1 : ∀ a ∈ S, 1 ≤ f a)
    (h : ∑ᶠ a ∈ S, f a = S.ncard) : ∀ a ∈ S, f a = 1 := by
  have h2 := finsum_mem_sub_one S hS f _ h
  rw [sub_self, finsum_mem_eq_finite_toFinset_sum _ hS] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a ha => sub_nonneg.mpr (h1 a (hS.mem_toFinset.mp ha)))).mp h2
  intro a ha
  have := h3 a (hS.mem_toFinset.mpr ha)
  linarith

theorem finsum_eq_sum_finsum_mem_of_disjoint {α ι : Type} [Fintype ι] (g : α → ℤ) (t : ι → Set α) (ht : ∀ i, (t i).Finite)
    (hdis : Pairwise (Function.onFun Disjoint t)) (hsupp : ∀ a, g a ≠ 0 → a ∈ ⋃ i, t i) :
    ∑ᶠ a, g a = ∑ i, ∑ᶠ a ∈ t i, g a := by
  have hU : (⋃ i, t i).Finite := Set.finite_iUnion ht
  have h1 : ∑ᶠ a, g a = ∑ a ∈ hU.toFinset, g a :=
    finsum_eq_sum_of_support_subset_of_finite g (fun a ha => hsupp a ha) hU
  rw [h1, ← finsum_mem_eq_finite_toFinset_sum g hU, finsum_mem_iUnion hdis ht, finsum_eq_sum_of_fintype]

end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
