import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassExtensionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n : ℕ}

theorem norm_positiveDetPart_le (φ : GL (Fin n) ℝ → ℂ) (C : ℝ) (h : ∀ g, ‖φ g‖ ≤ C) (x) : ‖pl φ x‖ ≤ C := by
  unfold pl; split_ifs
  · exact h x
  · simpa using (norm_nonneg _).trans (h 1)

theorem positiveDetPart_mul_of_det_pos (φ : GL (Fin n) ℝ → ℂ) (x o : GL (Fin n) ℝ) (hd : 0 < o.val.det) (h : φ (x * o) = φ x) :
    pl φ (x * o) = pl φ x := by
  unfold pl
  have : (0 < (x * o).val.det) ↔ 0 < x.val.det := by
    rw [Units.val_mul, det_mul]; exact mul_pos_iff_of_pos_right hd
  simp only [this, h]

theorem scalarMatrix_val_eq_smul_one₃ (t : ℝˣ) : (blockScalarDiagonal n t : GL (Fin n) ℝ).val = t.val • 1 := by
  ext a b
  simp [blockScalarDiagonal, diagonal_apply, one_apply]

theorem det_scalar_pos (t : ℝˣ) (ht : 0 < t.val) : 0 < (blockScalarDiagonal n t : GL (Fin n) ℝ).val.det := by
  rw [scalarMatrix_val_eq_smul_one₃, det_smul, det_one, mul_one]; exact pow_pos ht _

theorem conj_scalarMatrix_eq (t : ℝˣ) (x : GL (Fin n) ℝ) : x * blockScalarDiagonal n t * x⁻¹ = blockScalarDiagonal n t := by
  have : x * blockScalarDiagonal n t = blockScalarDiagonal n t * x := by
    apply Units.ext; rw [Units.val_mul, Units.val_mul, scalarMatrix_val_eq_smul_one₃]; simp
  rw [this, mul_inv_cancel_right]

theorem main : ClassicalMaassForms.St_q0 → ClassicalMaassForms.RationalScalarIsPositiveReal → ClassicalMaassForms.St_y1 → ClassicalMaassForms.St_loc → ClassicalMaassForms.AdelisationBoundedInvariant := by
  intro hq0 hqz hy1 hloc n τ e R N φ Φ hX
  obtain ⟨hk, hl⟩ := hloc n τ e R N φ Φ hX
  obtain ⟨q1, -, -, -, -, -, q7⟩ := hq0 n τ e
  obtain ⟨-, -, -, y4, y5⟩ := hy1 n τ e R N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    refine ⟨C + C, fun g => ?_⟩
    obtain ⟨c₁, c₂, x₁, x₂, h1, h2, h⟩ := hl g
    have := h 1
    rw [map_one, mul_one, mul_one, mul_one] at this
    rw [this]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_mul h1 (norm_positiveDetPart_le φ C hC _) (norm_nonneg _) zero_le_one).trans (one_mul C).le
    · exact (mul_le_mul h2 (norm_positiveDetPart_le φ C hC _) (norm_nonneg _) zero_le_one).trans (one_mul C).le
  · intro hr o ho hd g
    obtain ⟨c₁, c₂, x₁, x₂, -, -, h⟩ := hl g
    have h0 := h 1
    rw [map_one, mul_one, mul_one, mul_one] at h0
    rw [h o, h0, positiveDetPart_mul_of_det_pos φ x₁ o (by rw [hd]; exact one_pos) (hr o ho hd x₁),
      positiveDetPart_mul_of_det_pos φ x₂ o (by rw [hd]; exact one_pos) (hr o ho hd x₂)]
  · intro hz x g
    obtain ⟨t, ht, hx⟩ := hqz n τ e x
    obtain ⟨c₁, c₂, x₁, x₂, -, -, h⟩ := hl g
    have h0 := h 1
    rw [map_one, mul_one, mul_one, mul_one] at h0
    have hc : (blockScalarDiagonal n (zr ℚ x) : G ℚ n) * g = g * infinitePlaceEmbedding _ e (blockScalarDiagonal n t) := by
      have := q7 g (blockScalarDiagonal n t)
      rw [conj_scalarMatrix_eq] at this
      rw [hx]; exact (mul_inv_eq_iff_eq_mul.mp this).symm
    rw [hc, h _, h0, positiveDetPart_mul_of_det_pos φ x₁ _ (det_scalar_pos t ht) (hz _ _ t.val ht (scalarMatrix_val_eq_smul_one₃ t)),
      positiveDetPart_mul_of_det_pos φ x₂ _ (det_scalar_pos t ht) (hz _ _ t.val ht (scalarMatrix_val_eq_smul_one₃ t))]
  · intro M hM y g hy
    obtain ⟨a, b⟩ := y5 M y hM hy
    exact hk y g a b
  · rintro ⟨x, hx, hφ⟩ h0
    apply hφ
    have := hX.2.1 _ (y4 x hx)
    rw [(q1 x).1, h0] at this
    exact this.symm

end GeneralLinearForms.Proofs₂.MaassExtensionBound
