import Mathlib
set_option autoImplicit false
open Polynomial Matrix
noncomputable section
namespace ArtinGaloisProofs.InertHeckePolyShape

def sB {b : ℕ} : Unit ⊕ (Fin 2 × Fin b) → ℤ
  | Sum.inl _ => 0
  | Sum.inr (i, k) => if i = 0 then (k : ℤ) + 1 else -((k : ℤ) + 1)

theorem det_blk {R : Type} [CommRing R] {b : ℕ} (N : Matrix (Unit ⊕ (Fin 2 × Fin b)) (Unit ⊕ (Fin 2 × Fin b)) R)
    (hN : ∀ u u', sB u + sB u' ≠ 0 → N u u' = 0) :
    (1 - (X : R[X]) • N.map C).det = (1 - C (N (Sum.inl ()) (Sum.inl ())) * X) *
      ∏ k, (1 - C (N (Sum.inr (0, k)) (Sum.inr (1, k)) * N (Sum.inr (1, k)) (Sum.inr (0, k))) * X ^ 2) := by
  have e : (1 - (X : R[X]) • N.map C) = fromBlocks (of fun _ _ => 1 - C (N (Sum.inl ()) (Sum.inl ())) * X) 0 0
      (blockDiagonal fun k => !![1, -(C (N (Sum.inr (0, k)) (Sum.inr (1, k))) * X);
        -(C (N (Sum.inr (1, k)) (Sum.inr (0, k))) * X), 1]) := by
    ext u u'
    rcases u with ⟨⟩ | ⟨i, k⟩ <;> rcases u' with ⟨⟩ | ⟨i', k'⟩
    · simp
    · have := hN (Sum.inl ()) (Sum.inr (i', k')) (by fin_cases i' <;> simp [sB] <;> omega)
      simp [this]
    · have := hN (Sum.inr (i, k)) (Sum.inl ()) (by fin_cases i <;> simp [sB] <;> omega)
      simp [this]
    · by_cases hk : k = k'
      · subst hk
        fin_cases i <;> fin_cases i'
        · have := hN (Sum.inr (0, k)) (Sum.inr (0, k)) (by simp [sB]; omega)
          simp [this]
        · simp [blockDiagonal_apply]
        · simp [blockDiagonal_apply]
        · have := hN (Sum.inr (1, k)) (Sum.inr (1, k)) (by simp [sB]; omega)
          simp [this]
      · have := hN (Sum.inr (i, k)) (Sum.inr (i', k')) (by
          fin_cases i <;> fin_cases i' <;> simp [sB] <;> omega)
        simp [this, blockDiagonal_apply, hk]
  rw [e, det_fromBlocks_zero₂₁, det_blockDiagonal, det_unique]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [det_fin_two_of]
  simp only [map_mul]
  ring

end ArtinGaloisProofs.InertHeckePolyShape
