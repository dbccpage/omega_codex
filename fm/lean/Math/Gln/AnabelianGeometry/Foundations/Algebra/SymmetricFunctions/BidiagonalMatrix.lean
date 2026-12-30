import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
variable {R : Type} [Field R] {k : ℕ}

open Polynomial in
private theorem pd (D W : Matrix (Fin k) (Fin k) R) (t : D.BlockTriangular id) (j : ℕ) :
    ∑ I ∈ Finset.powersetCard j Finset.univ, det (of fun l => if l ∈ I then D *ᵥ W l else W l) =
      (Finset.univ.val.map fun i => D i i).esymm j * det W := by
  have co : ∀ g : Finset (Fin k) → R, (∑ I, C (g I) * X ^ I.card).coeff j = ∑ I ∈ Finset.powersetCard j Finset.univ, g I := fun g => by
    rw [finset_sum_coeff, Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
    simp only [coeff_C_mul_X_pow, eq_comm]
  rw [Finset.esymm_map_val, Finset.sum_mul, ← co, ← co]
  refine congrArg (fun p : R[X] => p.coeff j) ?_
  have e1 : ((X : R[X]) • (W * Dᵀ).map C + W.map C).det = ∑ I : Finset (Fin k), C ((∏ i ∈ I, D i i) * det W) * X ^ I.card := by
    rw [show (X : R[X]) • (W * Dᵀ).map C + W.map C = W.map C * (1 + (X : R[X]) • D.map C)ᵀ by
      rw [Matrix.map_mul, transpose_add, transpose_one, mul_add, mul_one, add_comm, transpose_smul, Matrix.mul_smul, transpose_map],
      det_mul, det_transpose, det_of_upperTriangular (M := 1 + (X : R[X]) • D.map C) fun a b l => by
        simp [t l, one_apply_ne (show a ≠ b from ne_of_gt l)]]
    simp only [Matrix.add_apply, one_apply_eq, Matrix.smul_apply, map_apply, smul_eq_mul]
    rw [Finset.prod_one_add, Finset.powerset_univ, Finset.mul_sum, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_prod]; ring
  rw [← e1]
  refine Eq.trans (Finset.sum_congr rfl fun I _ => ?_)
    ((detRowAlternating (n := Fin k) (R := R[X])).toMultilinearMap.map_add_univ _ _).symm
  have := (detRowAlternating (n := Fin k) (R := R[X])).toMultilinearMap.map_piecewise_smul (fun _ => X)
    ((of fun l => if l ∈ I then D *ᵥ W l else W l).map C) I
  rw [Finset.prod_const, smul_eq_mul, mul_comm] at this
  rw [RingHom.map_det]
  refine this.symm.trans (congrArg _ ?_)
  funext l i
  unfold Finset.piecewise
  split_ifs with h
  · change X * C ((if l ∈ I then D *ᵥ W l else W l) i) = X * C ((W * Dᵀ) l i)
    simp only [if_pos h, mul_apply, mulVec, dotProduct, mul_comm, transpose_apply]
  · change C ((if l ∈ I then D *ᵥ W l else W l) i) = C (W l i)
    rw [if_neg h]
def bidiagonalMatrix (α : Fin k → R) : Matrix (Fin k) (Fin k) R := of fun i j => if j = i then α i else if (j : ℕ) = i + 1 then 1 else 0
theorem bidiagonalMatrix_blockTriangular (α : Fin k → R) : (bidiagonalMatrix α).BlockTriangular id := fun a b l => by
  have : b < a := l
  simp only [bidiagonalMatrix, of_apply]
  rw [if_neg (by omega), if_neg (by omega)]
theorem bidiagonalMatrix_mulVec_apply (α x : Fin k → R) (i : Fin k) :
    (bidiagonalMatrix α *ᵥ x) i = α i * x i + if h : i + 1 < k then x ⟨i + 1, h⟩ else 0 := by
  have : ∀ j, bidiagonalMatrix α i j * x j = (if j = i then α i * x j else 0) + if (j : ℕ) = i + 1 then x j else 0 := fun j => by
    simp only [bidiagonalMatrix, of_apply]
    split_ifs <;> first | omega | simp
  simp only [mulVec, dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i + 1, h⟩ (fun b _ q => if_neg fun t => q (Fin.ext t)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)
def bidiagonalOrbit (α : Fin k → R) (n : ℤ) : Fin k → R := (bidiagonalMatrix α ^ n) *ᵥ fun i => if i + 1 = k then 1 else 0
theorem bidiagonalOrbit_add {α : Fin k → R} (h : ∀ i, α i ≠ 0) (n m : ℤ) : bidiagonalOrbit α (n + m) = (bidiagonalMatrix α ^ m) *ᵥ bidiagonalOrbit α n := by
  rw [bidiagonalOrbit, bidiagonalOrbit, mulVec_mulVec, add_comm, Matrix.zpow_add]
  rw [det_of_upperTriangular (bidiagonalMatrix_blockTriangular α), isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [bidiagonalMatrix] using h i
theorem bidiagonalOrbit_succ {α : Fin k → R} (h : ∀ i, α i ≠ 0) (n : ℤ) : bidiagonalOrbit α (n + 1) = bidiagonalMatrix α *ᵥ bidiagonalOrbit α n := by
  rw [bidiagonalOrbit_add h, zpow_one]
theorem bidiagonalOrbit_apply_of_le {α : Fin k → R} (h : ∀ i, α i ≠ 0) (n : ℕ) :
    ∀ i : Fin k, n + i + 1 ≤ k → bidiagonalOrbit α n i = if n + i + 1 = k then 1 else 0 := by
  induction n with
  | zero => intro i _; simp [bidiagonalOrbit]
  | succ n ih =>
    intro i l
    rw [Nat.cast_succ, bidiagonalOrbit_succ h, bidiagonalMatrix_mulVec_apply, ih i (by omega), if_neg (by omega), dif_pos (by omega), ih _ (by simp only; omega)]
    simp only [mul_zero, zero_add, show n + (i + 1) + 1 = n + 1 + i + 1 by ring]
def bidiagonalOrbitDet (α : Fin k → R) (a : Fin k → ℤ) : R := det (of fun l => bidiagonalOrbit α (a l + (l.rev : ℕ)))
theorem bidiagonalOrbitDet_zero {α : Fin k → R} (h : ∀ i, α i ≠ 0) : bidiagonalOrbitDet α 0 = 1 := by
  rw [bidiagonalOrbitDet, det_of_upperTriangular fun a b l => ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    have := i.val_rev
    rw [of_apply, Pi.zero_apply, zero_add, bidiagonalOrbit_apply_of_le h _ _ (by omega), if_pos (by omega)]
  · have := a.val_rev
    have : b < a := l
    rw [of_apply, Pi.zero_apply, zero_add, bidiagonalOrbit_apply_of_le h _ _ (by omega), if_neg (by omega)]
theorem isSchur_bidiagonalOrbitDet {α : Fin k → R} (h : ∀ i, α i ≠ 0) :
    IsSch (Finset.univ.val.map α) fun a => if Dom a then bidiagonalOrbitDet α a else 0 := by
  refine ⟨(if_pos antitone_const).trans (bidiagonalOrbitDet_zero h), fun a q => if_neg q, fun a q j => ?_⟩
  have := pd (bidiagonalMatrix α) (of fun l => bidiagonalOrbit α (a l + (l.rev : ℕ))) (bidiagonalMatrix_blockTriangular α) j
  simp only [show ∀ i, bidiagonalMatrix α i i = α i from fun i => if_pos rfl] at this
  simp only [if_pos q]
  rw [bidiagonalOrbitDet, ← this]
  refine Finset.sum_congr rfl fun I _ => Eq.trans (b := bidiagonalOrbitDet α (a + fun i => if i ∈ I then 1 else 0)) ?_ ?_
  · refine ite_eq_left_iff.2 fun t => ?_
    cases k with
    | zero => exact absurd (Subsingleton.antitone _) t
    | succ k =>
      obtain ⟨i, hi⟩ := not_forall.1 (mt Fin.antitone_iff_succ_le.2 t)
      have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
      refine (det_zero_of_row_eq lt.ne (congrArg (bidiagonalOrbit α) ?_)).symm
      have := q lt.le
      simp only [Pi.add_apply, Fin.val_rev, Fin.val_succ, Fin.val_castSucc] at hi ⊢
      split_ifs at hi ⊢ <;> omega
  · refine congrArg det (congrArg of (funext fun l => ?_))
    rw [Pi.add_apply]
    split_ifs
    · rw [add_right_comm, bidiagonalOrbit_succ h]; rfl
    · rw [add_zero]; rfl
theorem exists_fin_enumeration_ne_zero (A : Multiset R) (c : A.card = k) (h : 0 ∉ A) : ∃ α : Fin k → R, (∀ i, α i ≠ 0) ∧ Finset.univ.val.map α = A := by
  subst c
  induction A using Quotient.inductionOn with
  | _ l => exact ⟨l.get, fun i q => h (q ▸ List.get_mem l i), (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
