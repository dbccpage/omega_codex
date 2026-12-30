import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.BlockDecomposition

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ o, NormedAddCommGroup (V o)] [∀ o, NormedSpace K (V o)] [∀ o, IsUltrametricDist (V o)]

def diagonalBlockCoeff (γ : ι → K) (μ : ℝ) : ι → ι → K := fun o o' => if ‖γ o - γ o'‖ ≤ μ then 1 else 0
def offDiagonalBlockCoeff (γ : ι → K) (μ : ℝ) : ι → ι → K := fun o o' => if ‖γ o - γ o'‖ ≤ μ then 0 else 1
def adjointInverseBlockCoeff (γ : ι → K) (μ : ℝ) : ι → ι → K :=
  fun o o' => if ‖γ o - γ o'‖ ≤ μ then 0 else (γ o' - γ o)⁻¹

theorem diagonalScalarOperator_apply (γ : ι → K) (v : ∀ o, V o) (o : ι) : diagonalScalarOperator γ V v o = γ o • v o := rfl

theorem diagonalScalarOperator_mul_blockProjection (γ : ι → K) (o : ι) :
    diagonalScalarOperator γ V * blockProjection K V o = γ o • blockProjection K V o := by
  ext v o'
  simp only [ContinuousLinearMap.mul_apply, diagonalScalarOperator_apply, blockProjection_apply₂,
    ContinuousLinearMap.smul_apply, Pi.smul_apply]
  by_cases h : o' = o
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem blockProjection_diag (γ : ι → K) (o : ι) :
    blockProjection K V o * diagonalScalarOperator γ V = γ o • blockProjection K V o := by
  ext v o'
  simp only [ContinuousLinearMap.mul_apply, diagonalScalarOperator_apply, blockProjection_apply₂,
    ContinuousLinearMap.smul_apply, Pi.smul_apply]
  by_cases h : o' = o
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, smul_zero]

theorem diagonalScalarOperator_comm_blk (γ : ι → K) (c : ι → ι → K) (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    diagonalScalarOperator γ V * weightedBlockSum K V c A - weightedBlockSum K V c A * diagonalScalarOperator γ V =
      weightedBlockSum K V (fun o o' => c o o' * (γ o' - γ o)) A := by
  unfold weightedBlockSum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o' _ => ?_
  rw [mul_smul_comm, smul_mul_assoc,
    show diagonalScalarOperator γ V * (blockProjection K V o' * A * blockProjection K V o) =
      (diagonalScalarOperator γ V * blockProjection K V o') * A * blockProjection K V o by simp only [mul_assoc],
    show blockProjection K V o' * A * blockProjection K V o * diagonalScalarOperator γ V =
      blockProjection K V o' * A * (blockProjection K V o * diagonalScalarOperator γ V) by simp only [mul_assoc],
    diagonalScalarOperator_mul_blockProjection, blockProjection_diag, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_smul, ← sub_smul, ← mul_sub]

section mask

variable (γ : ι → K) {μ : ℝ} (hμ : 0 < μ)

theorem norm_center_sub_le_trans {a b c : ι} (hab : ‖γ a - γ b‖ ≤ μ) (hbc : ‖γ b - γ c‖ ≤ μ) :
    ‖γ a - γ c‖ ≤ μ := by
  calc ‖γ a - γ c‖ = ‖(γ a - γ b) + (γ b - γ c)‖ := by ring_nf
    _ ≤ max ‖γ a - γ b‖ ‖γ b - γ c‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ μ := max_le hab hbc

theorem norm_center_sub_le_symm {a b : ι} (hab : ‖γ a - γ b‖ ≤ μ) : ‖γ b - γ a‖ ≤ μ := by
  rwa [norm_sub_rev]

include hμ

theorem diagonalScalarOperator_comm_lin (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    diagonalScalarOperator γ V * weightedBlockSum K V (adjointInverseBlockCoeff γ μ) A - weightedBlockSum K V (adjointInverseBlockCoeff γ μ) A * diagonalScalarOperator γ V =
      weightedBlockSum K V (offDiagonalBlockCoeff γ μ) A := by
  rw [diagonalScalarOperator_comm_blk]
  refine weightedBlockSum_congr (fun o o' => ?_) A
  simp only [adjointInverseBlockCoeff, offDiagonalBlockCoeff]
  split_ifs with h
  · simp
  · have : γ o' - γ o ≠ 0 := by
      intro h0
      rw [← norm_sub_rev, h0, norm_zero] at h
      exact h hμ.le
    exact inv_mul_cancel₀ this

theorem diagonalPart_adjointInverse_eq_zero (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V (diagonalBlockCoeff γ μ) (weightedBlockSum K V (adjointInverseBlockCoeff γ μ) A) = 0 := by
  rw [weightedBlockSum_blk, ← weightedBlockSum_zero_coef (K := K) (V := V) A]
  refine weightedBlockSum_congr (fun o o' => ?_) A
  simp only [diagonalBlockCoeff, adjointInverseBlockCoeff]
  split_ifs <;> simp

theorem offDiagonalPart_diagonalPart_eq_zero (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V (offDiagonalBlockCoeff γ μ) (weightedBlockSum K V (diagonalBlockCoeff γ μ) A) = 0 := by
  rw [weightedBlockSum_blk, ← weightedBlockSum_zero_coef (K := K) (V := V) A]
  refine weightedBlockSum_congr (fun o o' => ?_) A
  simp only [diagonalBlockCoeff, offDiagonalBlockCoeff]
  split_ifs <;> simp

theorem diagonalPart_add_offDiagonalPart (A : (∀ o, V o) →L[K] (∀ o, V o)) :
    weightedBlockSum K V (diagonalBlockCoeff γ μ) A + weightedBlockSum K V (offDiagonalBlockCoeff γ μ) A = A := by
  rw [weightedBlockSum_add_coef]
  conv_rhs => rw [← weightedBlockSum_one (K := K) (V := V) A]
  refine weightedBlockSum_congr (fun o o' => ?_) A
  simp only [diagonalBlockCoeff, offDiagonalBlockCoeff]
  split_ifs <;> simp

theorem diagonalPart_mul_eq_zero (Y Z : (∀ o, V o) →L[K] (∀ o, V o)) (hY : weightedBlockSum K V (diagonalBlockCoeff γ μ) Y = 0)
    (hZ : weightedBlockSum K V (offDiagonalBlockCoeff γ μ) Z = 0) : weightedBlockSum K V (diagonalBlockCoeff γ μ) (Y * Z) = 0 := by
  have hY' : ∀ b b', ‖γ b - γ b'‖ ≤ μ → blockProjection K V b' * Y * blockProjection K V b = 0 := by
    intro b b' h
    have := blockProjection_mul_weightedBlockSum_mul (K := K) (V := V) (diagonalBlockCoeff γ μ) Y b b'
    rw [hY, mul_zero, zero_mul] at this
    simpa [diagonalBlockCoeff, h] using this.symm
  have hZ' : ∀ b b', ¬ ‖γ b - γ b'‖ ≤ μ → blockProjection K V b' * Z * blockProjection K V b = 0 := by
    intro b b' h
    have := blockProjection_mul_weightedBlockSum_mul (K := K) (V := V) (offDiagonalBlockCoeff γ μ) Z b b'
    rw [hZ, mul_zero, zero_mul] at this
    simpa [offDiagonalBlockCoeff, h] using this.symm
  have hsplit : ∀ b b', blockProjection K V b' * (Y * Z) * blockProjection K V b =
      ∑ m, (blockProjection K V b' * Y * blockProjection K V m) * (blockProjection K V m * Z * blockProjection K V b) := by
    intro b b'
    have h1 : Y * Z = Y * (∑ m, blockProjection K V m * blockProjection K V m) * Z := by
      simp only [blockProjection_mul, if_true, blockProjection_sum, mul_one]
    rw [h1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_assoc]
  unfold weightedBlockSum
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
  by_cases h : ‖γ b - γ b'‖ ≤ μ
  · rw [hsplit, Finset.sum_eq_zero, smul_zero]
    intro m _
    by_cases hm : ‖γ b - γ m‖ ≤ μ
    · rw [hY' m b' (norm_center_sub_le_trans γ (norm_center_sub_le_symm γ hm) h), zero_mul]
    · rw [hZ' b m hm, mul_zero]
  · simp [diagonalBlockCoeff, h]

end mask

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
