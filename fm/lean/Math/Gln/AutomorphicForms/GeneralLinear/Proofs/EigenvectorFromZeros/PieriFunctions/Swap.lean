import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AlgebraicAnalyticLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriColumnSwap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

variable {R : Type} [CommRing R] {m : ℕ}

theorem col_cc (x : Fin m → R) (i j : Fin m) : (col m x : GL (Fin (m + 1)) R).val i.castSucc j.castSucc = if i = j then 1 else 0 := by
  rw [ColumnsBlocksConjugation.col_apply]; simp [j.isLt.ne]
theorem col_cl (x : Fin m → R) (i : Fin m) : (col m x : GL (Fin (m + 1)) R).val i.castSucc (Fin.last m) = x i := by
  rw [ColumnsBlocksConjugation.col_apply]; simp [(Fin.castSucc_lt_last i).ne]
theorem col_lc (x : Fin m → R) (j : Fin m) : (col m x : GL (Fin (m + 1)) R).val (Fin.last m) j.castSucc = 0 := by
  rw [ColumnsBlocksConjugation.col_apply]; simp [(Fin.castSucc_lt_last j).ne']
theorem column_last_last (x : Fin m → R) : (col m x : GL (Fin (m + 1)) R).val (Fin.last m) (Fin.last m) = 1 := by
  rw [ColumnsBlocksConjugation.col_apply]; simp
theorem row_val (x : Fin m → R) (a b : Fin (m + 1)) : (row x).val a b = (col m x : GL (Fin (m + 1)) R).val b a := by
  show (1 - blk _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) b a = (1 + blk _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) b a
  simp only [Matrix.sub_apply, Matrix.add_apply, blk, of_apply]
  split_ifs <;> simp
theorem mid_cc (d : Rˣ) (h : GL (Fin m) R) (i j : Fin m) :
    (blockScalarDiagonal (m + 1) d * up m.le_succ h : GL (Fin (m + 1)) R).val i.castSucc j.castSucc = d * h.val i j := by
  show ((diagonal _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * (up m.le_succ h).val) _ _ = _
  rw [diagonal_mul, up_apply]; simp
theorem mid_cl (d : Rˣ) (h : GL (Fin m) R) (i : Fin m) :
    (blockScalarDiagonal (m + 1) d * up m.le_succ h : GL (Fin (m + 1)) R).val i.castSucc (Fin.last m) = 0 := by
  show ((diagonal _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * (up m.le_succ h).val) _ _ = _
  rw [diagonal_mul, up_apply]; simp [(Fin.castSucc_lt_last i).ne]
theorem mid_lc (d : Rˣ) (h : GL (Fin m) R) (j : Fin m) :
    (blockScalarDiagonal (m + 1) d * up m.le_succ h : GL (Fin (m + 1)) R).val (Fin.last m) j.castSucc = 0 := by
  show ((diagonal _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * (up m.le_succ h).val) _ _ = _
  rw [diagonal_mul, up_apply]; simp [(Fin.castSucc_lt_last j).ne']
theorem scalar_mul_blockEmbed_last_last (d : Rˣ) (h : GL (Fin m) R) :
    (blockScalarDiagonal (m + 1) d * up m.le_succ h : GL (Fin (m + 1)) R).val (Fin.last m) (Fin.last m) = d := by
  show ((diagonal _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * (up m.le_succ h).val) _ _ = _
  rw [diagonal_mul, up_apply]; simp

theorem sA (b r : Fin m → R) (i : Fin m) (f : Fin m → R) :
    ∑ k, ((if i = k then 1 else 0) + b i * r k) * f k = f i + b i * ∑ k, r k * f k := by
  simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem sA' (b r : Fin m → R) (j : Fin m) (f : Fin m → R) :
    ∑ k, f k * ((if k = j then 1 else 0) + b k * r j) = f j + (∑ k, f k * b k) * r j := by
  simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

theorem key (b r : Fin m → R) (d : Rˣ) (e : (d : R) * (1 + ∑ i, r i * b i) = 1) (h : GL (Fin m) R)
    (hh : ∀ i j, (d : R) * h.val i j = (if i = j then 1 else 0) + b i * r j) :
    (col m b : GL (Fin (m + 1)) R) * row r = row (fun j => d * r j) * (blockScalarDiagonal (m + 1) d * up m.le_succ h) * col m fun i => d * b i := by
  refine Units.ext (Matrix.ext fun a c => ?_)
  have P : ∀ a c, (row (fun j => d * r j) * (blockScalarDiagonal (m + 1) d * up m.le_succ h)).val a c =
      ∑ k, (row (fun j => (d : R) * r j)).val a k * (blockScalarDiagonal (m + 1) d * up m.le_succ h : GL (Fin (m + 1)) R).val k c := fun a c => by
    rw [Units.val_mul, mul_apply]
  rw [Units.val_mul, Units.val_mul, mul_apply, mul_apply]
  simp only [P, Fin.sum_univ_castSucc, row_val]
  set s := ∑ i, r i * b i with hs
  have e1 : ∀ k, ∑ l, (d : R) * r l * ((if l = k then 1 else 0) + b l * r k) = r k := fun k => by
    rw [sA']
    have : ∑ l, (d : R) * r l * b l = d * s := by rw [hs, Finset.mul_sum]; simp [mul_assoc]
    rw [this]; linear_combination r k * e
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) c <;>
    simp only [col_cc, col_cl, col_lc, column_last_last, mid_cc, mid_cl, mid_lc, scalar_mul_blockEmbed_last_last, hh, e1]
  · simp
    have : ∑ l, r l * ((d : R) * b l) = d * s := by rw [hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; linear_combination -e
  · simp
  · simp only [mul_zero, add_zero, Finset.sum_const_zero, zero_mul, mul_one]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sA]
    have : ∑ l, r l * ((d : R) * b l) = d * s := by rw [hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; linear_combination -b i * e
  · simp

theorem main : St_swap := fun R _ m b r d e => by
  have d0 : (d : R) ≠ 0 := d.ne_zero
  have inv : (of fun i j => ((if i = j then 1 else 0) + b i * r j) / (d : R) : Matrix (Fin m) (Fin m) R) *
      (of fun i j => (d : R) * ((if i = j then 1 else 0) - d * b i * r j)) = 1 := by
    ext i j
    rw [mul_apply, one_apply]
    have : ∀ k, (of fun i j => ((if i = j then 1 else 0) + b i * r j) / (d : R) : Matrix (Fin m) (Fin m) R) i k *
        (of fun i j => (d : R) * ((if i = j then 1 else 0) - d * b i * r j) : Matrix (Fin m) (Fin m) R) k j =
        ((if i = k then 1 else 0) + b i * r k) * ((if k = j then 1 else 0) - d * b k * r j) := fun k => by
      simp only [of_apply]; field_simp
    rw [Finset.sum_congr rfl fun k _ => this k, sA]
    have : ∑ k, r k * ((if k = j then 1 else 0) - (d : R) * b k * r j) = r j - d * r j * ∑ k, r k * b k := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; linear_combination (-b i * r j) * e
  refine ⟨⟨_, _, inv, mul_eq_one_comm.1 inv⟩, fun i j => rfl, key b r d e _ fun i j => ?_⟩
  show (d : R) * (((if i = j then 1 else 0) + b i * r j) / (d : R)) = _
  field_simp
end GeneralLinearForms.Proofs₂.PieriColumnSwap
