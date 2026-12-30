import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.ThreeBlocks
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

section key
variable {K : Type} [Field K] {n r : ℕ}

theorem inv_smul_ne (s : K) (hs : s ≠ 0) (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A.det) :
    (s • A)⁻¹ = s⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul A hA, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem zeroPaddedColumnBlock_mul_zeroPaddedRowBlock {m : ℕ} (X Y : Matrix (Fin r) (Fin r) K) :
    zeroPaddedColumnBlock (m := m) X * zeroPaddedRowBlock (m := m) Y = fromBlocks (X * Y) 0 0 0 := by
  ext p q; rcases p with i | i <;> rcases q with j | j <;> simp [Matrix.mul_apply, zeroPaddedColumnBlock, zeroPaddedRowBlock]

theorem key (h : 2 * r < n) (t : K) (ht : t ≠ 0) (a₁ a₂ ub₁ ub₂ : Matrix (Fin r) (Fin r) K)
    (h₁ : IsUnit a₁.det) (h₂ : IsUnit a₂.det) :
    (upperLeftBlockEmbed₂ n (ub₁ * ((-t) • a₁)) * lowerRightBlockEmbed n ub₂ * upperRightBlockUnipotent n (((-t) • a₁)⁻¹) * upperLeftBlockEmbed₂ n a₁⁻¹) *
        (fromBlocks 1 0 (zeroPaddedRowBlock (m := n - 2 * r) (t • (1 : Matrix (Fin r) (Fin r) K))) 1).submatrix (e3 n r h.le) (e3 n r h.le) =
      blockSwapMatrix n r * (upperLeftBlockEmbed₂ n (ub₂ * (t • a₂)) * lowerRightBlockEmbed n ub₁ * upperRightBlockUnipotent n ((t • a₂)⁻¹) * upperLeftBlockEmbed₂ n a₂⁻¹) := by
  simp only [upperLeftBlockEmbed2_eq_submatrix_fromBlocks h.le, lowerRightBlockEmbed_eq_submatrix_fromBlocks h.le, upperRightBlockUnipotent_eq_submatrix_fromBlocks h, s0_rep h, submatrix_mul_equiv]
  congr 1
  have i1 : a₁ * a₁⁻¹ = 1 := Matrix.mul_nonsing_inv a₁ h₁
  have i2 : a₂ * a₂⁻¹ = 1 := Matrix.mul_nonsing_inv a₂ h₂
  have i3 : (-(t • a₁))⁻¹ = -(t⁻¹ • a₁⁻¹) := by
    rw [← neg_smul, inv_smul_ne (-t) (neg_ne_zero.2 ht) a₁ h₁, inv_neg, neg_smul]
  have i4 : (t • a₂)⁻¹ = t⁻¹ • a₂⁻¹ := inv_smul_ne t ht a₂ h₂
  simp [fromBlocks_multiply, fromBlocks_mul_zeroPaddedColumnBlock, zeroPaddedColumnBlock_mul, zeroPaddedRowBlock_mul_fromBlocks, mul_zeroPaddedRowBlock, zeroPaddedColumnBlock_mul_zeroPaddedRowBlock, i3, i4, Matrix.mul_assoc,
    i1, i2, smul_smul, ht]
  refine ⟨by simp [fromBlocks_add], by ext p c; rcases p with i | i <;> simp [zeroPaddedColumnBlock], ?_⟩
  ext c d
  simp [Matrix.mul_apply, Fintype.sum_sum_type, zeroPaddedRowBlock, zeroPaddedColumnBlock, Matrix.one_apply]

end key
end ArtinGaloisProofs.SplitUnfolding
