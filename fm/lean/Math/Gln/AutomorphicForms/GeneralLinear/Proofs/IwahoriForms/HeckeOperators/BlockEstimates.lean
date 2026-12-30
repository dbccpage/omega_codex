import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.IwahoriMatrices
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ResidueField

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
open GeneralLinearForms.Proofs₂.TypeSubgroup

variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

def HasEntriesNormLtOne (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ a b, ‖M a b‖ < 1

theorem lt_sub {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_neg]))

theorem le_sub {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem Sm_mul_Ig {X Y : Matrix (Fin n) (Fin n) K} (hX : HasEntriesNormLtOne X) (hY : IsIntegralMatrix₁₄ Y) : HasEntriesNormLtOne (X * Y) := fun a b => by
  rw [mul_apply]
  exact norm_sum_lt_one₂ _ _ fun c _ => by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hY _ _)) (hX _ _)

theorem Ig_mul_Sm {X Y : Matrix (Fin n) (Fin n) K} (hX : IsIntegralMatrix₁₄ X) (hY : HasEntriesNormLtOne Y) : HasEntriesNormLtOne (X * Y) := fun a b => by
  rw [mul_apply]
  exact norm_sum_lt_one₂ _ _ fun c _ => by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hX _ _)) (hY _ _)

theorem nd1 {y z : Matrix (Fin n) (Fin n) K} (hy : IsIntegralMatrix₁₄ y) (hz : IsIntegralMatrix₁₄ z) (h : z * y = 1) : ‖y.det‖ = 1 := by
  have e : z.det * y.det = 1 := by rw [← det_mul, h, det_one]
  have n1 := congrArg norm e
  rw [norm_mul, norm_one] at n1
  refine le_antisymm (det_le y hy) ?_
  calc 1 = ‖z.det‖ * ‖y.det‖ := n1.symm
    _ ≤ 1 * ‖y.det‖ := mul_le_mul_of_nonneg_right (det_le z hz) (norm_nonneg _)
    _ = ‖y.det‖ := one_mul _

theorem adj_eq {y z : Matrix (Fin n) (Fin n) K} (h : z * y = 1) : y.adjugate = y.det • z := by
  calc y.adjugate = (z * y) * y.adjugate := by rw [h, one_mul]
    _ = z * (y * y.adjugate) := Matrix.mul_assoc _ _ _
    _ = y.det • z := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

theorem integral_of_mul_eq_one_of_norm_det_eq_one {y z : Matrix (Fin n) (Fin n) K} (hy : IsIntegralMatrix₁₄ y) (hd : ‖y.det‖ = 1) (h : z * y = 1) : IsIntegralMatrix₁₄ z := fun a b => by
  have := isIntegralMatrix_adjugate hy a b
  rw [adj_eq h, Matrix.smul_apply, smul_eq_mul, norm_mul, hd, one_mul] at this; exact this

theorem lowerSmall_of_mul_eq_one_of_norm_det_eq_one {y z : Matrix (Fin n) (Fin n) K} (hy : IsIntegralMatrix₁₄ y) (hl : Lw y) (hd : ‖y.det‖ = 1) (h : z * y = 1) : Lw z :=
  fun a b hab => by
  have := upperTriangularMod_adjugate hy hl a b hab
  rw [adj_eq h, Matrix.smul_apply, smul_eq_mul, norm_mul, hd, one_mul] at this; exact this

theorem integral_one_matrix : IsIntegralMatrix₁₄ (1 : Matrix (Fin n) (Fin n) K) := fun a b => by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

theorem integral_block_of_norm_le_one {i : ℕ} {β : Blk n i → K} (h : ∀ p, ‖β p‖ ≤ 1) : IsIntegralMatrix₁₄ (blk β) := fun a b => by
  simp only [blk, of_apply]; split_ifs <;> simp [h]

theorem Ig_one_sub_blk {i : ℕ} {β : Blk n i → K} (h : ∀ p, ‖β p‖ ≤ 1) : IsIntegralMatrix₁₄ (1 - blk β) := fun a b => by
  rw [Matrix.sub_apply]; exact le_sub (integral_one_matrix a b) (integral_block_of_norm_le_one h a b)

theorem integral_one_add_block {i : ℕ} {β : Blk n i → K} (h : ∀ p, ‖β p‖ ≤ 1) : IsIntegralMatrix₁₄ (1 + blk β) := fun a b => by
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (integral_one_matrix a b) (integral_block_of_norm_le_one h a b))

theorem Lw_one_sub_blk {i : ℕ} (β : Blk n i → K) : Lw (1 - blk β) := fun a b hab => by
  have h1 : ¬(a.val < i ∧ i ≤ b.val) := fun h => by have : b.val < a.val := hab; omega
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab)]
  simp [blk, h1]

theorem lowerSmall_one_add_block {i : ℕ} (β : Blk n i → K) : Lw (1 + blk β) := fun a b hab => by
  have h1 : ¬(a.val < i ∧ i ≤ b.val) := fun h => by have : b.val < a.val := hab; omega
  rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab)]
  simp [blk, h1]

variable (K n) in
def TailDiagonalProjector (i : ℕ) : Matrix (Fin n) (Fin n) K := diagonal fun c => if i ≤ c.val then 1 else 0
variable (K n) in
def Ed' (i : ℕ) : Matrix (Fin n) (Fin n) K := diagonal fun c => if i ≤ c.val then 0 else 1

theorem Ed_eq_one_sub (i : ℕ) : TailDiagonalProjector K n i = 1 - Ed' K n i := by
  rw [eq_sub_iff_add_eq, TailDiagonalProjector, Ed', diagonal_add, ← diagonal_one]
  congr 1; ext c; split_ifs <;> simp

theorem key {i : ℕ} {y z : Matrix (Fin n) (Fin n) K} (hy : IsIntegralMatrix₁₄ y) (hzl : Lw z) (hzy : z * y = 1)
    {β : Blk n i → K} (hβ : ∀ p : Blk n i, ‖β p - (y * TailDiagonalProjector K n i * z) p.1.1 p.1.2‖ < 1) (a b : Fin n)
    (ha : a.val < i) (hb : i ≤ b.val) : ‖((1 - blk β) * y) a b‖ < 1 := by
  have S : HasEntriesNormLtOne (TailDiagonalProjector K n i * z * Ed' K n i) := fun c e => by
    rw [TailDiagonalProjector, Ed', mul_diagonal, diagonal_mul]
    split_ifs with h1 h2
    · simp
    · rw [one_mul, mul_one]; exact hzl _ _ (show e.val < c.val by omega)
    · simp
    · simp
  have h1 : z * TailDiagonalProjector K n i * y = 1 - z * Ed' K n i * y := by
    rw [Ed_eq_one_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hzy]
  have id : y * TailDiagonalProjector K n i * z * TailDiagonalProjector K n i * y = y * TailDiagonalProjector K n i - y * (TailDiagonalProjector K n i * z * Ed' K n i) * y := by
    calc y * TailDiagonalProjector K n i * z * TailDiagonalProjector K n i * y = y * TailDiagonalProjector K n i * (z * TailDiagonalProjector K n i * y) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have R : ∀ e, ‖(blk β - y * TailDiagonalProjector K n i * z * TailDiagonalProjector K n i) a e‖ < 1 := fun e => by
    rw [Matrix.sub_apply]
    conv => enter [1, 1, 2]; rw [TailDiagonalProjector, mul_diagonal]
    by_cases he : i ≤ e.val
    · rw [if_pos he, mul_one]
      have : blk β a e = β ⟨(a, e), ha, he⟩ := by simp [blk, ha, he]
      rw [this]; exact hβ ⟨(a, e), ha, he⟩
    · have : blk β a e = 0 := by simp [blk, he]
      rw [this, if_neg he]; simp
  have r : ‖((blk β - y * TailDiagonalProjector K n i * z * TailDiagonalProjector K n i) * y) a b‖ < 1 := by
    rw [mul_apply]
    exact norm_sum_lt_one₂ _ _ fun c _ => by
      rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hy _ _)) (R c)
  have s := Sm_mul_Ig (Ig_mul_Sm hy S) hy a b
  have yE : (y * TailDiagonalProjector K n i) a b = y a b := by rw [TailDiagonalProjector, mul_diagonal, if_pos hb, mul_one]
  have e1 : ((1 - blk β) * y) a b = (y * (TailDiagonalProjector K n i * z * Ed' K n i) * y) a b -
      ((blk β - y * TailDiagonalProjector K n i * z * TailDiagonalProjector K n i) * y) a b := by
    have : (1 - blk β) * y = y - (blk β - y * TailDiagonalProjector K n i * z * TailDiagonalProjector K n i) * y - y * TailDiagonalProjector K n i * z * TailDiagonalProjector K n i * y := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [this, id]
    simp only [Matrix.sub_apply]
    rw [yE]; ring
  rw [e1]; exact lt_sub s r

end GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
