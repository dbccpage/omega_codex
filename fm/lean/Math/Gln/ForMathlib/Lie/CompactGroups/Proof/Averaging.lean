import Mathlib

open MeasureTheory Matrix
open scoped MatrixOrder

namespace Science.CompactGroups

theorem exists_conj_mem_orthogonalGroup {G n : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℝ) (hρ : Continuous ρ) :
    ∃ Q : GL n ℝ, ∀ g, Q.val * ρ g * (Q⁻¹).val ∈ orthogonalGroup n ℝ := by
  borelize G
  let μ := (Measure.haar : Measure G).inv
  have int {f : G → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  let S : Matrix n n ℝ := of fun i j => ∫ g, ((ρ g)ᵀ * ρ g) i j ∂μ
  have form (v w : n → ℝ) : v ⬝ᵥ S *ᵥ w = ∫ g, ρ g *ᵥ v ⬝ᵥ ρ g *ᵥ w ∂μ := by
    have (g : G) : ρ g *ᵥ v ⬝ᵥ ρ g *ᵥ w = ∑ i, ∑ j, v i * (((ρ g)ᵀ * ρ g) i j * w j) := by
      rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec]
      simp [dotProduct, mulVec, Finset.mul_sum]
    simp only [this]
    rw [integral_finsetSum _ fun i _ => int (by fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i _ => int (by fun_prop)]
    simp [S, mulVec, dotProduct, Finset.mul_sum, integral_const_mul, integral_mul_const]
  have pos : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => ?_) fun v hv => ?_
    · simp [S, mul_apply, mul_comm]
    · rw [star_trivial, form]
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _)
        (fun g => dotProduct_self_star_nonneg _) (by simpa using hv)
  have inv (g) : (ρ g)ᵀ * S * ρ g = S := by
    refine Matrix.ext_iff_mulVec.2 fun w => dotProduct_eq _ _ fun v => ?_
    rw [dotProduct_comm _ v, dotProduct_comm _ v, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      form, form, ← integral_mul_right_eq_self (fun h => ρ h *ᵥ v ⬝ᵥ ρ h *ᵥ w) g]
    simp
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 pos.posSemidef.nonneg
  have hB : S = Bᵀ * B := hB
  obtain ⟨Q, rfl⟩ : IsUnit B := by
    have := pos.det_pos.ne'
    rw [hB, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul this).isUnit
  refine ⟨Q, fun g => ?_⟩
  rw [mem_orthogonalGroup_iff', transpose_mul, transpose_mul]
  calc _ = (Q⁻¹).valᵀ * ((ρ g)ᵀ * (Q.valᵀ * Q.val) * ρ g) * (Q⁻¹).val := by simp only [mul_assoc]
    _ = (Q.val * (Q⁻¹).val)ᵀ * (Q.val * (Q⁻¹).val) := by rw [← hB, inv, hB, transpose_mul]; simp only [mul_assoc]
    _ = 1 := by simp

end Science.CompactGroups
