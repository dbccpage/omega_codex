import Mathlib

universe u v w

namespace PadicSections
namespace O

theorem finsum_comp_eq_of_card_fibre_cast_eq_one {α : Type u} {β : Type v} {k : Type w} [Field k] (s : Set α) (t : Set β)
    (φ : α → β) (f : β → k) (ht : t.Finite) (hmap : ∀ a ∈ s, φ a ∈ t)
    (exists_place_above₆ : ∀ x ∈ t, {a | a ∈ s ∧ φ a = x}.Finite ∧ ((Nat.card {a // a ∈ s ∧ φ a = x} : ℕ) : k) = 1) :
    s.Finite ∧ ∑ᶠ a ∈ s, f (φ a) = ∑ᶠ x ∈ t, f x := by
  classical
  have hs : s.Finite := by
    refine (ht.biUnion fun x hx => (exists_place_above₆ x hx).1).subset ?_
    intro a ha
    exact Set.mem_biUnion (hmap a ha) ⟨ha, rfl⟩
  refine ⟨hs, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ ht]
  rw [← Finset.sum_fiberwise_of_maps_to (s := hs.toFinset) (t := ht.toFinset) (g := φ)
    (fun a ha => by simpa using hmap a (by simpa using ha))]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ∈ t := by simpa using hx
  have hc : (hs.toFinset.filter fun a => φ a = x).card = Nat.card {a // a ∈ s ∧ φ a = x} := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun a => by simp
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const, hc,
    nsmul_eq_mul, (exists_place_above₆ x hx').2, one_mul]

end O
end PadicSections
