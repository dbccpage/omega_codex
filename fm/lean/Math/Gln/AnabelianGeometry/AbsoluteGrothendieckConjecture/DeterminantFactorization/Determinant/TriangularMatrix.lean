import Mathlib
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open Matrix
noncomputable section

def borderedDiagonalMatrix {K : Type} [Field K] {r : ℕ} (e t : Fin r → K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun a c => Fin.lastCases (motive := fun _ => K)
    (Fin.lastCases (motive := fun _ => K) 1 (fun _ => 0) c)
    (fun i => Fin.lastCases (motive := fun _ => K) (t i) (fun i' => if i = i' then e i else 0) c) a

section
variable {K : Type} [Field K] {r : ℕ} (e t : Fin r → K)

theorem triangularMatrix_last_last_eq_one : borderedDiagonalMatrix e t (Fin.last r) (Fin.last r) = 1 := by simp [borderedDiagonalMatrix]
theorem D_lc (i : Fin r) : borderedDiagonalMatrix e t (Fin.last r) i.castSucc = 0 := by simp [borderedDiagonalMatrix]
theorem borderedDiagonalMatrix_castSucc_last (i : Fin r) : borderedDiagonalMatrix e t i.castSucc (Fin.last r) = t i := by simp [borderedDiagonalMatrix]
theorem borderedDiagonalMatrix_castSucc_castSucc (i i' : Fin r) : borderedDiagonalMatrix e t i.castSucc i'.castSucc = if i = i' then e i else 0 := by
  simp [borderedDiagonalMatrix]

theorem D_tri : (borderedDiagonalMatrix e t).BlockTriangular id := by
  intro a c hca
  induction a using Fin.lastCases with
  | last =>
    induction c using Fin.lastCases with
    | last => exact absurd hca (lt_irrefl _)
    | cast i' => exact D_lc e t i'
  | cast i =>
    induction c using Fin.lastCases with
    | last => exact absurd hca (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast i' =>
      rw [borderedDiagonalMatrix_castSucc_castSucc, if_neg]
      rintro rfl
      exact lt_irrefl _ hca

theorem borderedDiagonalMatrix_prod_diag : ∏ a, borderedDiagonalMatrix e t a a = ∏ i, e i := by
  rw [Fin.prod_univ_castSucc, triangularMatrix_last_last_eq_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [borderedDiagonalMatrix_castSucc_castSucc, if_pos rfl]

theorem D_sum_c {V : Type} [AddCommGroup V] [Module K V] (v : Fin (r + 1) → V) (i : Fin r) :
    ∑ a, borderedDiagonalMatrix e t i.castSucc a • v a = e i • v i.castSucc + t i • v (Fin.last r) := by
  classical
  rw [Fin.sum_univ_castSucc, borderedDiagonalMatrix_castSucc_last]
  congr 1
  simp only [borderedDiagonalMatrix_castSucc_castSucc, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem D_sum_l {V : Type} [AddCommGroup V] [Module K V] (v : Fin (r + 1) → V) :
    ∑ a, borderedDiagonalMatrix e t (Fin.last r) a • v a = v (Fin.last r) := by
  rw [Fin.sum_univ_castSucc, triangularMatrix_last_last_eq_one, one_smul]
  simp only [D_lc, zero_smul, Finset.sum_const_zero, zero_add]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.De
