import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem fin_val_add_one_eq_ite {m : ℕ} (i : Fin (m + 2)) :
    ((i + 1 : Fin (m + 2)) : ℕ) = if i = Fin.last (m + 1) then 0 else (i : ℕ) + 1 := Fin.val_add_one i

theorem det_cyclicShift_submatrix_succ {k : Type} [Field k] {m : ℕ} (w : Fin (m + 2) → k)
    (N : Matrix (Fin (m + 2)) (Fin (m + 2)) k[X])
    (hN : ∀ i j, N i j = (if i = j then (X : k[X]) else 0) - C (if j = i + 1 then w i else 0)) :
    (N.submatrix Fin.succ Fin.succ).det = (X : k[X]) ^ (m + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · have : ∀ r : Fin (m + 1), N r.succ r.succ = X := by
      intro r
      simp only [hN, if_true]
      rw [if_neg]
      · simp
      intro h
      have h2 := congrArg Fin.val h
      rw [fin_val_add_one_eq_ite] at h2
      split_ifs at h2 <;> simp at h2
    simp only [Matrix.submatrix_apply, this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    simp only [Matrix.submatrix_apply, hN]
    have hij' : (j : ℕ) < i := hij
    rw [if_neg, if_neg]
    · simp
    · intro h
      have h2 := congrArg Fin.val h
      rw [fin_val_add_one_eq_ite] at h2
      split_ifs at h2 <;> simp at h2 <;> omega
    · intro h
      have h2 := congrArg Fin.val h
      simp at h2; omega

theorem det_cyclicShift_submatrix_castSucc {k : Type} [Field k] {m : ℕ} (w : Fin (m + 2) → k)
    (N : Matrix (Fin (m + 2)) (Fin (m + 2)) k[X])
    (hN : ∀ i j, N i j = (if i = j then (X : k[X]) else 0) - C (if j = i + 1 then w i else 0)) :
    (N.submatrix Fin.castSucc Fin.succ).det = ∏ r : Fin (m + 1), -C (w r.castSucc) := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Matrix.submatrix_apply, hN]
    rw [if_neg, if_pos]
    · simp
    · apply Fin.ext
      rw [fin_val_add_one_eq_ite, if_neg (Fin.castSucc_ne_last r)]
      simp
    · intro h
      have h2 := congrArg Fin.val h
      simp at h2
  · intro i j hij
    simp only [Matrix.submatrix_apply, hN]
    have hij' : (i : ℕ) < j := hij
    rw [if_neg, if_neg]
    · simp
    · intro h
      have h2 := congrArg Fin.val h
      rw [fin_val_add_one_eq_ite, if_neg (Fin.castSucc_ne_last i)] at h2
      simp at h2; omega
    · intro h
      have h2 := congrArg Fin.val h
      simp at h2; omega

theorem det_cyclicWeightedShift {k : Type} [Field k] {m : ℕ} (w : Fin (m + 2) → k)
    (N : Matrix (Fin (m + 2)) (Fin (m + 2)) k[X])
    (hN : ∀ i j, N i j = (if i = j then (X : k[X]) else 0) - C (if j = i + 1 then w i else 0)) :
    N.det = (X : k[X]) ^ (m + 2) - C (∏ j, w j) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_single (Fin.last m)]
  · rw [Fin.succAbove_zero, det_cyclicShift_submatrix_succ w N hN, Fin.succ_last, Fin.succAbove_last,
      det_cyclicShift_submatrix_castSucc w N hN]
    have h00 : N 0 0 = X := by
      rw [hN]; simp
    have hl0 : N (Fin.last (m + 1)) 0 = -C (w (Fin.last (m + 1))) := by
      rw [hN, if_neg (Fin.last_pos.ne' ∘ fun h => by rw [h]), if_pos (Fin.last_add_one (m + 1)).symm]
      simp
    rw [h00, hl0, Fin.prod_univ_castSucc w, Finset.prod_neg, map_mul, map_prod]
    have hs : ((-1 : k[X]) ^ (m + 1)) * ((-1) ^ (m + 1)) = 1 := by rw [← mul_pow]; simp
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last, Finset.card_univ, Fintype.card_fin,
      Nat.succ_eq_add_one]
    linear_combination (-(C (w (Fin.last (m + 1)))) * ∏ r : Fin (m + 1), C (w r.castSucc)) * hs
  · intro i _ hi
    have : N i.succ 0 = 0 := by
      rw [hN, if_neg (Fin.succ_ne_zero i), if_neg]
      · simp
      intro h
      have h2 := congrArg Fin.val h
      have hne : i.succ ≠ Fin.last (m + 1) := fun h' => hi (by rw [← Fin.succ_last] at h'; exact Fin.succ_injective _ h')
      rw [fin_val_add_one_eq_ite, if_neg hne] at h2
      simp at h2
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

theorem charpoly_cyclicShift_holds : CyclicWeightedShiftCharpoly := by
  intro k _ n hn w A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← LinearMap.charpoly_toMatrix A (Pi.basisFun k (Fin (m + 1)))]
  have hM : ∀ i j, LinearMap.toMatrix (Pi.basisFun k (Fin (m + 1))) (Pi.basisFun k (Fin (m + 1))) A i j =
      if j = i + 1 then w i else 0 := by
    intro i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, hA, finRotate_apply,
      Pi.single_apply]
    split_ifs <;> simp_all [eq_comm]
  have hN : ∀ i j, Matrix.charmatrix (LinearMap.toMatrix (Pi.basisFun k (Fin (m + 1)))
      (Pi.basisFun k (Fin (m + 1))) A) i j =
      (if i = j then (X : k[X]) else 0) - C (if j = i + 1 then w i else 0) := by
    intro i j
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, hM]
  unfold Matrix.charpoly
  rcases m with _ | m
  · rw [Matrix.det_fin_one, hN, if_pos rfl, if_pos (show (0 : Fin (0 + 1)) = 0 + 1 from rfl),
      Fin.prod_univ_one]
    simp
  · exact det_cyclicWeightedShift w _ hN

end G
end PadicSections
