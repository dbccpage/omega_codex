import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypotheses

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_lower_triangle_single {h : ℕ} {A K : Type} [CommRing A] [CommRing K] (f : A →+* K) (t : A) {i0 l0 : Fin h} (hl : l0 < i0)
    (Z : Fin h → Fin h → K) :
    ∑ i, ∑ l, (if l < i then f (if i = i0 ∧ l = l0 then t else 0) * Z i l else 0) = f t * Z i0 l0 := by
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single l0]
  · simp [hl]
  · intro b _ hb
    simp [hb]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sum_lower_triangle_single_sub_single {h : ℕ} {A K : Type} [CommRing A] [CommRing K] (f : A →+* K) (t t' : A) {i0 l0 i1 l1 : Fin h}
    (hl : l0 < i0) (hl' : l1 < i1) (Z : Fin h → Fin h → K) :
    ∑ i, ∑ l, (if l < i then f ((if i = i0 ∧ l = l0 then t else 0) - if i = i1 ∧ l = l1 then t' else 0) * Z i l
      else 0) = f t * Z i0 l0 - f t' * Z i1 l1 := by
  rw [← sum_lower_triangle_single f t hl Z, ← sum_lower_triangle_single f t' hl' Z, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hli : l < i
  · simp only [if_pos hli, map_sub, sub_mul]
  · simp only [if_neg hli, sub_zero]

theorem r1_lin {h : ℕ} {K : Type} [Field K] (f : ℤ_[p] →+* K) (hf : Function.Injective f)
    (Ω : Fin h → Fin h → ℤ_[p]) (Y : Fin h → Fin h → K) (hΩ : ∀ i l, Ω l i = - Ω i l)
    (hY : ∀ i l, Y l i = - Y i l) (hY0 : ∀ i, Y i i = 0)
    (H : ∀ ψ : Fin h → Fin h → ℤ_[p], ∑ i, ∑ l, (if l < i then ψ i l * Ω i l else 0) = 0 →
      ∑ i, ∑ l, (if l < i then f (ψ i l) * Y i l else 0) = 0) : ∃ t : K, ∀ i l, Y i l = t * f (Ω i l) := by
  suffices h1 : ∃ t : K, ∀ i l, l < i → Y i l = t * f (Ω i l) by
    obtain ⟨t, ht⟩ := h1
    refine ⟨t, fun i l => ?_⟩
    rcases lt_trichotomy l i with h | rfl | h
    · exact ht i l h
    · have h2 : Ω l l = 0 := self_eq_neg.1 (hΩ l l)
      rw [hY0, h2, map_zero, mul_zero]
    · rw [hY, hΩ, ht l i h, map_neg, mul_neg]
  by_cases h0 : ∀ i l, l < i → Ω i l = 0
  · refine ⟨0, fun i l hl => ?_⟩
    have := H (fun i' l' => if i' = i ∧ l' = l then 1 else 0) (Finset.sum_eq_zero fun i' _ =>
      Finset.sum_eq_zero fun l' _ => by
        by_cases hli : l' < i'
        · rw [if_pos hli, h0 _ _ hli, mul_zero]
        · rw [if_neg hli])
    rw [sum_lower_triangle_single f 1 hl Y, map_one, one_mul] at this
    rw [this, zero_mul]
  push Not at h0
  obtain ⟨i1, l1, hl1, hne⟩ := h0
  have hne' : f (Ω i1 l1) ≠ 0 := fun h => hne (hf (h.trans (map_zero f).symm))
  refine ⟨Y i1 l1 / f (Ω i1 l1), fun i l hl => ?_⟩
  have := H (fun i' l' => (if i' = i ∧ l' = l then Ω i1 l1 else 0) - if i' = i1 ∧ l' = l1 then Ω i l else 0)
    ((sum_lower_triangle_single_sub_single (RingHom.id _) _ _ hl hl1 Ω).trans (by simp [mul_comm]))
  rw [sum_lower_triangle_single_sub_single f _ _ hl hl1 Y] at this
  field_simp
  linear_combination this

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
