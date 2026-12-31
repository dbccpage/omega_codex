import Mathlib

namespace PadicSections
namespace G
namespace ClassSumRegrouping

theorem sum_card_filter_mul_eq_sum {ι Γ k : Type} [CommRing k] (X : Finset ι) (S' : Finset Γ)
    (p : ι → Γ → Prop) [∀ x s, Decidable (p x s)] (t : ι → k) (u : Γ → k)
    (hu : ∀ x ∈ X, ∀ s ∈ S', p x s → u s = t x) (h1 : ∀ x ∈ X, ∃! s, s ∈ S' ∧ p x s) :
    ∑ s ∈ S', ((X.filter (fun x => p x s)).card : k) * u s = ∑ x ∈ X, t x := by
  have e1 : ∀ s ∈ S', ((X.filter (fun x => p x s)).card : k) * u s =
      ∑ x ∈ X, if p x s then t x else 0 := by
    intro s hs
    rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    exact hu x hx.1 s hs hx.2
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨s0, ⟨hs0, hp0⟩, hu0⟩ := h1 x hx
  rw [Finset.sum_eq_single_of_mem s0 hs0, if_pos hp0]
  intro s hs hne
  rw [if_neg]
  exact fun hp => hne (hu0 s ⟨hs, hp⟩)

end ClassSumRegrouping
end G
end PadicSections
