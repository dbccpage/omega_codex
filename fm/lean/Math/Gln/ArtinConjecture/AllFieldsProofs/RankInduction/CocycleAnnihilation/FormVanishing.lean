import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCocycle
open ArtinAllFields.Gal ArtinAllFields.Gal.Det

variable {n : ℕ} {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]

theorem one_eq_sum : (1 : MatrixVectorAlgebra n R) = ∑ m, MatrixVectorAlgebra.e m m := by
  conv_lhs => rw [MatrixVectorAlgebra.eq_sum (1 : MatrixVectorAlgebra n R)]
  simp [Matrix.one_apply, ite_smul]

theorem eq_zero_right (f : MatrixVectorAlgebra n R →ₗ[R] E) (hc : ∀ b, b.y = 0 → f b = 0) (h : ∀ i l : Fin (n + 1), f (MatrixVectorAlgebra.e i l) = 0)
    (b : MatrixVectorAlgebra n R) : f b = 0 := by
  rw [MatrixVectorAlgebra.eq_sum b]
  simp [map_add, map_sum, map_smul, h, hc _ (MatrixVectorAlgebra.z_y _)]

variable (B : MatrixVectorAlgebra n R →ₗ[R] MatrixVectorAlgebra n R →ₗ[R] E) (hc : ∀ a b, a.y = 0 → B a b = 0)
  (sk : ∀ a b, B a b = - B b a) (h51 : ∀ a b c, B (a * b) c = B a (b * c) + B b (c * a))
  (h1 : ∀ a, B a 1 = 0) (hd : ∀ i k : Fin (n + 1), i ≠ k → B (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e i k) = 0)
  (hj : ∀ j : Fin n, B (MatrixVectorAlgebra.e j.succ j.castSucc) (MatrixVectorAlgebra.e j.castSucc j.succ) = 0)
include hc sk h51 h1 hd hj

theorem rad (a b : MatrixVectorAlgebra n R) : B a b = 0 := by
  have hc' : ∀ a b, b.y = 0 → B a b = 0 := fun a b h => by rw [sk, hc _ _ h, neg_zero]
  have one : ∀ c, B 1 c = 0 := fun c => by rw [sk, h1, neg_zero]
  have d0 : ∀ i k l : Fin (n + 1), k ≠ i → l ≠ i → B (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e k l) = 0 := fun i k l hk hl => by
    have := h51 (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e k l)
    rw [MatrixVectorAlgebra.e_left, MatrixVectorAlgebra.e_mul_ne (Ne.symm hk), MatrixVectorAlgebra.e_mul_ne hl] at this
    simpa using this
  have d1 : ∀ i k l : Fin (n + 1), B (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e k l) = 0 := fun i k l => by
    by_cases hk : k = i
    · subst hk
      by_cases hl : l = k
      · subst hl
        have := h51 (MatrixVectorAlgebra.e l l) (MatrixVectorAlgebra.e l l) (MatrixVectorAlgebra.e l l)
        rw [MatrixVectorAlgebra.e_left] at this
        simpa using this
      · exact hd k l (Ne.symm hl)
    by_cases hl : l = i
    · subst hl
      have s := one (MatrixVectorAlgebra.e k l)
      rw [one_eq_sum, map_sum, LinearMap.sum_apply, Fintype.sum_eq_add k l hk fun x hx => d0 x k l hx.1.symm hx.2.symm,
        hd k l hk, zero_add] at s
      exact s
    · exact d0 i k l hk hl
  have d2 : ∀ i c, B (MatrixVectorAlgebra.e i i) c = 0 := fun i => eq_zero_right _ (fun b h => hc' _ _ h) (d1 i)
  have r2 : ∀ i k c, B (MatrixVectorAlgebra.e i k) c = B (MatrixVectorAlgebra.e i k) (c * MatrixVectorAlgebra.e i i) := fun i k c => by
    have := h51 (MatrixVectorAlgebra.e i i) (MatrixVectorAlgebra.e i k) c
    rwa [MatrixVectorAlgebra.e_left, d2, zero_add] at this
  have r3 : ∀ i k c, B (MatrixVectorAlgebra.e i k) c = B (MatrixVectorAlgebra.e i k) (MatrixVectorAlgebra.e k k * c) := fun i k c => by
    have := h51 (MatrixVectorAlgebra.e i k) (MatrixVectorAlgebra.e k k) c
    rwa [MatrixVectorAlgebra.e_right, d2, add_zero] at this
  have r4 : ∀ i k l m : Fin (n + 1), ¬ (l = k ∧ m = i) → B (MatrixVectorAlgebra.e i k) (MatrixVectorAlgebra.e l m) = 0 := fun i k l m h => by
    by_cases hm : m = i
    · have hl : l ≠ k := fun hl => h ⟨hl, hm⟩
      rw [r3, MatrixVectorAlgebra.e_mul_ne (Ne.symm hl), map_zero]
    · rw [r2, MatrixVectorAlgebra.e_mul_ne hm, map_zero]
  have r5 : ∀ i k : Fin (n + 1), i ≠ k → B (MatrixVectorAlgebra.e i k) (MatrixVectorAlgebra.e k i) = 0 := fun i k hik => by
    by_cases a1 : i.1 + 1 = k.1
    · have := hj ⟨i.1, by omega⟩
      have e1 : (⟨i.1, by omega⟩ : Fin n).castSucc = i := Fin.ext rfl
      have e2 : (⟨i.1, by omega⟩ : Fin n).succ = k := Fin.ext (by simp [a1])
      rw [e1, e2] at this
      rw [sk, this, neg_zero]
    by_cases a2 : k.1 + 1 = i.1
    · have := hj ⟨k.1, by omega⟩
      have e1 : (⟨k.1, by omega⟩ : Fin n).castSucc = k := Fin.ext rfl
      have e2 : (⟨k.1, by omega⟩ : Fin n).succ = i := Fin.ext (by simp [a2])
      rwa [e1, e2] at this
    obtain ⟨m, m1, m2, m3⟩ : ∃ m : Fin (n + 1), (i ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ i) ∧
        ¬ (m ≤ k ∧ k ≤ i ∨ i ≤ k ∧ k ≤ m) ∧ ¬ (k ≤ i ∧ i ≤ m ∨ m ≤ i ∧ i ≤ k) := by
      rcases lt_or_gt_of_ne hik with h | h
      · exact ⟨⟨i.1 + 1, by omega⟩, by simp only [Fin.le_def] at *; omega, by simp only [Fin.le_def] at *; omega,
          by simp only [Fin.le_def] at *; omega⟩
      · exact ⟨⟨i.1 - 1, by omega⟩, by simp only [Fin.le_def] at *; omega, by simp only [Fin.le_def] at *; omega,
          by simp only [Fin.le_def] at *; omega⟩
    have := h51 (MatrixVectorAlgebra.e i m) (MatrixVectorAlgebra.e m k) (MatrixVectorAlgebra.e k i)
    rwa [MatrixVectorAlgebra.e_mul m1, hc' _ _ (MatrixVectorAlgebra.e_mul_out m2), hc' _ _ (MatrixVectorAlgebra.e_mul_out m3), add_zero] at this
  have all : ∀ i l i' l' : Fin (n + 1), B (MatrixVectorAlgebra.e i l) (MatrixVectorAlgebra.e i' l') = 0 := fun i l i' l' => by
    by_cases h : i = l
    · subst h; exact d1 i i' l'
    by_cases h' : i' = l ∧ l' = i
    · rw [h'.1, h'.2]; exact r5 i l h
    · exact r4 i l i' l' h'
  refine eq_zero_right (B a) (fun b h => hc' _ _ h) (fun i' l' => ?_) b
  rw [← LinearMap.flip_apply]
  exact eq_zero_right (B.flip (MatrixVectorAlgebra.e i' l')) (fun b h => hc _ _ h) (fun i l => all i l i' l') a

end ArtinAllFieldsProofs.CyclotomicCocycle
