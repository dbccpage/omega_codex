import Mathlib

namespace PadicSections
namespace G
namespace SpecialLinearVectorMove

open Matrix

theorem bad_vec {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) S) (h : ¬ (M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 0 0 = M 1 1)) :
    ∃ Y : Fin 2 → R, (IsUnit (Y 0) ∨ IsUnit (Y 1)) ∧ ∀ r : S, M *ᵥ (fun i => φ (Y i)) ≠ r • (fun i => φ (Y i)) := by
  by_contra hc
  push Not at hc
  obtain ⟨r0, h0⟩ := hc ![1, 0] (Or.inl (by simp))
  obtain ⟨r1, h1⟩ := hc ![0, 1] (Or.inr (by simp))
  obtain ⟨r2, h2⟩ := hc ![1, 1] (Or.inl (by simp))
  have a0 := congrFun h0 0
  have a1 := congrFun h0 1
  have b0 := congrFun h1 0
  have b1 := congrFun h1 1
  have c0 := congrFun h2 0
  have c1 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1 c0 c1
  apply h
  refine ⟨a1, b0, ?_⟩
  rw [a0, b1] at *
  rw [b0] at c0
  rw [a1] at c1
  simp at c0 c1
  rw [c0, c1]

theorem sl_of_unit {R : Type} [CommRing R] (X : Fin 2 → R) (h : IsUnit (X 0) ∨ IsUnit (X 1)) :
    ∃ A : Matrix (Fin 2) (Fin 2) R, A.det = 1 ∧ A *ᵥ ![1, 0] = X := by
  rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨!![X 0, 0; X 1, (u⁻¹ : Rˣ)], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hu]; simp
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨!![X 0, -(u⁻¹ : Rˣ); X 1, 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hu]; simp
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem move {R : Type} [CommRing R] (X Y : Fin 2 → R) (hX : IsUnit (X 0) ∨ IsUnit (X 1))
    (hY : IsUnit (Y 0) ∨ IsUnit (Y 1)) :
    ∃ N : Matrix (Fin 2) (Fin 2) R, N.det = 1 ∧ N *ᵥ X = Y := by
  obtain ⟨A, hA, hAX⟩ := sl_of_unit X hX
  obtain ⟨B, hB, hBY⟩ := sl_of_unit Y hY
  refine ⟨B * A.adjugate, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_adjugate, hA, hB]; simp
  · rw [← hAX, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.adjugate_mul, hA, one_smul,
      Matrix.mul_one, hBY]

end SpecialLinearVectorMove
end G
end PadicSections
