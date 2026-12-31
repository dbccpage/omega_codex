import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
set_option autoImplicit false
open scoped Matrix Polynomial
open Polynomial
namespace ArtinAllFieldsProofs.CompanionTwistCharpoly
variable {K : Type} [Field K]

theorem comp_charpoly {n : ℕ} (a d : Fin (n + 1) → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of (fun i j : Fin (n + 1) => if i.val = 0 then a j else if i.val = j.val + 1 then (1 : K) else 0) *
        Matrix.diagonal d).charpoly =
      X ^ (n + 1) - ∑ i : Fin (n + 1), C (a i * ∏ j : Fin (n + 1) with j.val ≤ i.val, d j) * X ^ (n + 1 - (i.val + 1)) := by
  classical
  set M := Matrix.of (fun i j : Fin (n + 1) => if i.val = 0 then a j else if i.val = j.val + 1 then (1 : K) else 0) *
        Matrix.diagonal d with hM
  have hMa : ∀ i j, M i j = (if i.val = 0 then a j else if i.val = j.val + 1 then (1 : K) else 0) * d j :=
    fun i j => by rw [hM, Matrix.mul_diagonal]; rfl
  set v : Fin (n + 1) → K[X] := fun j => C (∏ l : Fin (n + 1) with l.val < j.val, d l) * X ^ (n - j.val) with hv
  set F : K[X] := X ^ (n + 1) -
    ∑ i : Fin (n + 1), C (a i * ∏ j : Fin (n + 1) with j.val ≤ i.val, d j) * X ^ (n + 1 - (i.val + 1)) with hF
  have hle : ∀ i : Fin (n + 1), (∏ l : Fin (n + 1) with l.val ≤ i.val, d l) =
      d i * ∏ l : Fin (n + 1) with l.val < i.val, d l := by
    intro i
    have e : (Finset.univ.filter fun l : Fin (n + 1) => l.val ≤ i.val) =
        insert i (Finset.univ.filter fun l : Fin (n + 1) => l.val < i.val) := by
      ext l; simp [le_iff_lt_or_eq, Fin.ext_iff, or_comm]
    rw [e, Finset.prod_insert (by simp)]
  have key : M.charmatrix *ᵥ v = fun i => if i = 0 then F else 0 := by
    funext i
    have e : ∀ j, M.charmatrix i j * v j = (if i = j then X * v j else 0) - C (M i j) * v j := by
      intro j
      rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, sub_mul, ite_mul, zero_mul]
    simp only [Matrix.mulVec, dotProduct, e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [if_pos rfl, hF]
      congr 1
      · simp [hv, ← pow_succ']
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hMa, if_pos (by simp), hle, hv]
        simp only [map_mul, Nat.add_sub_add_right]
        ring
    · rw [if_neg (Fin.succ_ne_zero i), Finset.sum_eq_single i.castSucc]
      · rw [hMa, if_neg (by simp), if_pos (by simp), hv]
        simp only [Fin.val_succ, Fin.val_castSucc, one_mul]
        have e2 := hle i.castSucc
        simp only [Fin.val_castSucc] at e2
        have e3 : (Finset.univ.filter fun l : Fin (n + 1) => l.val < i.val + 1) =
            Finset.univ.filter fun l : Fin (n + 1) => l.val ≤ i.val := by
          ext l; simp
        rw [e3, e2, map_mul, ← mul_assoc (C _), ← map_mul]
        have e4 : n - i.val = n - (i.val + 1) + 1 := by omega
        rw [e4, pow_succ, map_mul]
        ring
      · intro j _ hj
        rw [hMa, if_neg (by simp), if_neg (fun h => hj (Fin.ext (by simp at h ⊢; omega))), zero_mul, map_zero, zero_mul]
      · simp
  have hadj : M.charmatrix.adjugate (Fin.last n) 0 = C (∏ l : Fin n, d l.castSucc) := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_of_isUpperTriangular]
    · have e : ∀ l : Fin n, (M.charmatrix.submatrix (Fin.succAbove 0) (Fin.succAbove (Fin.last n))) l l =
          (-1 : K[X]) * C (d l.castSucc) := by
        intro l
        rw [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, Matrix.charmatrix_apply_ne _ _ _
          (by simp [Fin.ext_iff]), hMa, if_neg (by simp), if_pos (by simp)]
        simp
      rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_mul_distrib, map_prod, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← pow_add]
      simp
    · intro i j hij
      have hij' : j.val < i.val := hij
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, Matrix.charmatrix_apply_ne _ _ _
          (by simp [Fin.ext_iff]; omega), hMa, if_neg (by simp), if_neg (by simp; omega)]
      simp
  have h1 := congrArg (fun w => (M.charmatrix.adjugate *ᵥ w) (Fin.last n)) key
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul] at h1
  have h2 : (M.charmatrix.adjugate *ᵥ fun i => if i = 0 then F else 0) (Fin.last n) =
      M.charmatrix.adjugate (Fin.last n) 0 * F := by
    simp [Matrix.mulVec, dotProduct]
  rw [h2, hadj] at h1
  have h3 : v (Fin.last n) = C (∏ l : Fin n, d l.castSucc) := by
    have : (∏ l : Fin (n + 1) with l.val < n, d l) = ∏ l : Fin n, d l.castSucc := by
      rw [Finset.prod_filter, Fin.prod_univ_castSucc]
      simp
    rw [hv]; dsimp only; rw [Fin.val_last, this, Nat.sub_self, pow_zero, mul_one]
  rw [h3, mul_comm] at h1
  have hne : (C (∏ l : Fin n, d l.castSucc) : K[X]) ≠ 0 :=
    C_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun l _ => hd _)
  exact mul_left_cancel₀ hne h1

end ArtinAllFieldsProofs.CompanionTwistCharpoly
