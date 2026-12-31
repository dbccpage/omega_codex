import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.BlockEstimates

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
open GeneralLinearForms.Proofs₂.TypeSubgroup

variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

theorem partialDiagonal_inv_mul_mul_apply {i : ℕ} (τ : Kˣ) (N : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    (((blockScalarDiagonal i τ : GL (Fin n) K)⁻¹).val * N * (blockScalarDiagonal i τ : GL (Fin n) K).val) a b =
      (if a.val < i then (↑τ⁻¹ : K) else 1) * N a b * (if b.val < i then (τ : K) else 1) := by
  show ((diagonal _ : Matrix (Fin n) (Fin n) K) * N * (diagonal _ : Matrix (Fin n) (Fin n) K)) a b = _
  rw [mul_diagonal, diagonal_mul]

theorem dia_inv_conj_entry_bounds {i : ℕ} (τ : Kˣ) (hτ : ‖(τ : K)‖ < 1) (hs : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(τ : K)‖)
    {N : Matrix (Fin n) (Fin n) K} (hN : IsIntegralMatrix₁₄ N) (hl : Lw N) (hu : ∀ a b : Fin n, a.val < i → i ≤ b.val → ‖N a b‖ < 1) :
    IsIntegralMatrix₁₄ (((blockScalarDiagonal i τ : GL (Fin n) K)⁻¹).val * N * (blockScalarDiagonal i τ : GL (Fin n) K).val) ∧
      Lw (((blockScalarDiagonal i τ : GL (Fin n) K)⁻¹).val * N * (blockScalarDiagonal i τ : GL (Fin n) K).val) := by
  have p0 : 0 < ‖(τ : K)‖ := norm_pos_iff.2 τ.ne_zero
  have c1 : ∀ x : K, (↑τ⁻¹ : K) * x * τ = x := fun x => by
    rw [mul_right_comm, Units.inv_mul, one_mul]
  constructor
  · intro a b
    rw [partialDiagonal_inv_mul_mul_apply]
    by_cases ha : a.val < i <;> by_cases hb : b.val < i
    · rw [if_pos ha, if_pos hb, c1]; exact hN a b
    · rw [if_pos ha, if_neg hb, mul_one, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
      rw [inv_mul_le_iff₀ p0, mul_one]
      exact hs _ (hu a b ha (not_lt.1 hb))
    · rw [if_neg ha, if_pos hb, one_mul, norm_mul]
      exact mul_le_one₀ (hN a b) (norm_nonneg _) hτ.le
    · rw [if_neg ha, if_neg hb, one_mul, mul_one]; exact hN a b
  · intro a b hab
    have hab' : b.val < a.val := hab
    rw [partialDiagonal_inv_mul_mul_apply]
    by_cases ha : a.val < i <;> by_cases hb : b.val < i
    · rw [if_pos ha, if_pos hb, c1]; exact hl a b hab
    · omega
    · rw [if_neg ha, if_pos hb, one_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hN a b)) hτ
    · rw [if_neg ha, if_neg hb, one_mul, mul_one]; exact hl a b hab

def W (i : ℕ) (τ : Kˣ) (β : Blk n i → K) (y : GL (Fin n) K) : GL (Fin n) K := (blockScalarDiagonal i τ)⁻¹ * (uni β)⁻¹ * y * blockScalarDiagonal i τ

theorem W_val (i : ℕ) (τ : Kˣ) (β : Blk n i → K) (y : GL (Fin n) K) :
    (W i τ β y).val = ((blockScalarDiagonal i τ : GL (Fin n) K)⁻¹).val * ((1 - blk β) * y.val) * (blockScalarDiagonal i τ : GL (Fin n) K).val := by
  rw [W, Units.val_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc ((blockScalarDiagonal i τ : GL (Fin n) K)⁻¹).val]
  rfl

theorem clA {i : ℕ} (τ : Kˣ) (hτ : ‖(τ : K)‖ < 1) (hs : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(τ : K)‖) (y : GL (Fin n) K)
    (hy : IsIntegralMatrix₁₄ y.val) (hyl : Lw y.val) (hz : IsIntegralMatrix₁₄ y.inv) {β : Blk n i → K} (h1 : ∀ p, ‖β p‖ ≤ 1)
    (hβ : ∀ p : Blk n i, ‖β p - (y.val * TailDiagonalProjector K n i * y.inv) p.1.1 p.1.2‖ < 1) :
    IsIntegralMatrix₁₄ (W i τ β y).val ∧ IsIntegralMatrix₁₄ (W i τ β y).inv ∧ Lw (W i τ β y).val := by
  have dy := nd1 hy hz y.inv_val
  have zl : Lw y.inv := lowerSmall_of_mul_eq_one_of_norm_det_eq_one hy hyl dy y.inv_val
  have P := dia_inv_conj_entry_bounds τ hτ hs (isIntegralMatrix_mul (Ig_one_sub_blk h1) hy) (upperTriangularMod_mul (Ig_one_sub_blk h1) (Lw_one_sub_blk β) hy hyl)
    (key hy zl y.inv_val hβ)
  rw [← W_val] at P
  refine ⟨P.1, integral_of_mul_eq_one_of_norm_det_eq_one P.1 ?_ (W i τ β y).inv_val, P.2⟩
  have du : ‖(1 - blk β : Matrix (Fin n) (Fin n) K).det‖ = 1 := nd1 (Ig_one_sub_blk h1) (integral_one_add_block h1) (uni β).val_inv
  have dd : ((blockScalarDiagonal i τ : GL (Fin n) K)⁻¹).val.det * (blockScalarDiagonal i τ : GL (Fin n) K).val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  have nd := congrArg norm dd
  rw [norm_mul, norm_one] at nd
  rw [W_val, det_mul, det_mul, det_mul, norm_mul, norm_mul, norm_mul, du, dy, one_mul, mul_one, nd]

theorem clB {i : ℕ} (τ : Kˣ) (β β' : Blk n i → K) (h : IsIntegralMatrix₁₄ (W i τ β' (uni β)).val) (p : Blk n i) :
    ‖β p - β' p‖ ≤ ‖(τ : K)‖ := by
  have p0 : 0 < ‖(τ : K)‖ := norm_pos_iff.2 τ.ne_zero
  have := h p.1.1 p.1.2
  rw [W_val, partialDiagonal_inv_mul_mul_apply, if_pos p.2.1, if_neg (not_lt.2 p.2.2), mul_one, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
    inv_mul_le_iff₀ p0, mul_one] at this
  have e : ((1 - blk β') * (uni β).val) p.1.1 p.1.2 = β p - β' p := by
    have : (1 - blk β') * (uni β).val = 1 + blk β - blk β' := by
      show (1 - blk β') * (1 + blk β) = _
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, blk_mul, add_zero]
    have ne : p.1.1 ≠ p.1.2 := fun e => by have := p.2; rw [e] at this; omega
    rw [this, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne ne, zero_add]
    simp [blk, p.2.1, p.2.2]
  rwa [e] at this

end GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
