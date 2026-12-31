import Mathlib
noncomputable section
namespace PadicSections.G.LocalCurveModels
namespace OrbitSums
theorem orbit_sum {T : Type} [DecidableEq T] (Emb : Finset T) (O : T → Finset T) (rep : Finset T → T)
    (h1 : ∀ τ ∈ Emb, τ ∈ O τ) (h2 : ∀ τ ∈ Emb, O τ ⊆ Emb) (h3 : ∀ τ ∈ Emb, ∀ τ' ∈ O τ, O τ' = O τ)
    (hrep : ∀ o ∈ Emb.image O, rep o ∈ Emb ∧ O (rep o) = o) (w : T → ℤ) (h4 : ∀ τ ∈ Emb, ∀ τ' ∈ O τ, w τ' = w τ)
    (p : T → Prop) [DecidablePred p] :
    ∑ τ ∈ Emb, (if p τ then w τ else 0) = ∑ o ∈ Emb.image O, w (rep o) * ((o.filter p).card : ℤ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := O) (t := Emb.image O) (fun τ hτ => Finset.mem_image_of_mem O hτ)]
  refine Finset.sum_congr rfl fun o ho => ?_
  obtain ⟨hr, hro⟩ := hrep o ho
  have exists_place_above₆ : Emb.filter (fun τ => O τ = o) = o := by
    ext τ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hτ, rfl⟩; exact h1 τ hτ
    · intro hτ
      have hτ' : τ ∈ O (rep o) := by rw [hro]; exact hτ
      exact ⟨h2 _ hr hτ', (h3 _ hr τ hτ').trans hro⟩
  rw [exists_place_above₆]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hτo : τ ∈ o := (Finset.mem_filter.1 hτ).1
  rw [Nat.cast_one, mul_one]
  exact h4 _ hr τ (by rw [hro]; exact hτo)
end OrbitSums
end PadicSections.G.LocalCurveModels
