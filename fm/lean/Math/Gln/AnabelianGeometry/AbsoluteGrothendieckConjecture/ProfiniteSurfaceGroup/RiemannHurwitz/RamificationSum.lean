import Mathlib

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂

theorem eq_one_of_sum_eq_of_le_card {α : Type} (T : Finset α) (e : α → ℤ) (d : ℕ) (h1 : ∀ a ∈ T, 1 ≤ e a)
    (hsum : ∑ a ∈ T, e a = d) (hc : d ≤ T.card) : ∀ a ∈ T, e a = 1 := by
  have h0 : ∀ a ∈ T, 0 ≤ e a - 1 := fun a ha => sub_nonneg.2 (h1 a ha)
  have h2 : ∑ a ∈ T, (e a - 1) = 0 := by
    have h3 : ∑ a ∈ T, (e a - 1) = d - T.card := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 : 0 ≤ ∑ a ∈ T, (e a - 1) := Finset.sum_nonneg h0
    have : (d : ℤ) ≤ T.card := by exact_mod_cast hc
    linarith
  intro a ha
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h2 a ha
  linarith

theorem finsum_sub_one_eq_mul_card_sub_card {α β : Type} (π : α → β) (e : α → ℤ) (d : ℤ) (S : Finset β) (S' : Finset α)
    (hS' : ∀ a, a ∈ S' ↔ π a ∈ S) (hout : ∀ a, π a ∉ S → e a = 1)
    (hd : ∀ b ∈ S, ∑ᶠ a ∈ {a | π a = b}, e a = d) : ∑ᶠ a, (e a - 1) = d * S.card - S'.card := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := S') _ fun a ha => by
    by_contra h
    refine Function.mem_support.1 ha ?_
    rw [hout a fun hh => h (Finset.mem_coe.2 ((hS' a).2 hh))]
    ring]
  have k1 : ∑ a ∈ S', e a = d * S.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S') (t := S) (g := π) fun a ha => (hS' a).1 ha]
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← hd b hb, ← finsum_mem_coe_finset]
    refine finsum_mem_congr (Set.ext fun a => ?_) fun _ _ => rfl
    rw [Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨(hS' a).2 (h ▸ hb), h⟩⟩
  rw [Finset.sum_sub_distrib, k1, Finset.sum_const, nsmul_eq_mul, mul_one]

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
