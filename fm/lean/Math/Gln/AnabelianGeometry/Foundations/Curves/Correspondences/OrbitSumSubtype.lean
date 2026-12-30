import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.OrbitSum
noncomputable section
namespace PadicSections.G.LocalCurveModels
namespace OrbitSums
theorem orbit_sum' {T : Type} [DecidableEq T] (Emb : Finset T) (O : T → Finset T) (rep : (Emb.image O) → T)
    (h1 : ∀ τ ∈ Emb, τ ∈ O τ) (h2 : ∀ τ ∈ Emb, O τ ⊆ Emb) (h3 : ∀ τ ∈ Emb, ∀ τ' ∈ O τ, O τ' = O τ)
    (hrep : ∀ o, rep o ∈ Emb ∧ O (rep o) = o.1) (w : T → ℤ) (h4 : ∀ τ ∈ Emb, ∀ τ' ∈ O τ, w τ' = w τ)
    (p : T → Prop) [DecidablePred p] :
    ∑ τ ∈ Emb, (if p τ then w τ else 0) = ∑ o : Emb.image O, w (rep o) * ((o.1.filter p).card : ℤ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := O) (t := Emb.image O) (fun τ hτ => Finset.mem_image_of_mem O hτ)]
  rw [← Finset.sum_attach (Emb.image O)]
  refine Finset.sum_congr rfl fun o _ => ?_
  obtain ⟨hr, hro⟩ := hrep o
  have exists_place_above₆ : Emb.filter (fun τ => O τ = o.1) = o.1 := by
    ext τ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hτ, h⟩; rw [← h]; exact h1 τ hτ
    · intro hτ
      have hτ' : τ ∈ O (rep o) := by rw [hro]; exact hτ
      exact ⟨h2 _ hr hτ', (h3 _ hr τ hτ').trans hro⟩
  rw [exists_place_above₆]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hτo : τ ∈ o.1 := (Finset.mem_filter.1 hτ).1
  rw [Nat.cast_one, mul_one]
  exact h4 _ hr τ (by rw [hro]; exact hτo)
end OrbitSums
end PadicSections.G.LocalCurveModels
