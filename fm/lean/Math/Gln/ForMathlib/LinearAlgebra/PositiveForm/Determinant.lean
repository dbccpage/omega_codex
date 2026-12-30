import Gln.ForMathlib.Analysis.SumBounds
import Gln.ForMathlib.LinearAlgebra.BlockMatrix.Diagonal
import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.LinearAlgebra.Spectrum.Eigenvalue
import Gln.ForMathlib.LinearAlgebra.PositiveForm.Basic

open RCLike (re)
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {N E : Matrix n n 𝕜}

theorem PosDef.exists_simultaneous_diagonalization (hN : N.PosDef) (hE : E.IsHermitian) :
    ∃ (P : Matrix n n 𝕜) (μ : n → ℝ), IsUnit P ∧ N = star P * P ∧
      E = star P * diagonal (fun i ↦ (μ i : 𝕜)) * P := by
  obtain ⟨R, hR, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hN.isStrictlyPositive
  obtain ⟨F, hF, rfl⟩ : ∃ F : Matrix n n 𝕜, F.IsHermitian ∧ E = star R * F * R := by
    have unit := (isUnit_iff_isUnit_det R).1 hR
    refine ⟨R⁻¹ᴴ * E * R⁻¹, isHermitian_conjTranspose_mul_mul _ hE, ?_⟩
    simp [star_eq_conjTranspose, ← mul_assoc, ← conjTranspose_mul, nonsing_inv_mul R unit,
      nonsing_inv_mul_cancel_right R _ unit]
  refine ⟨star hF.eigenvectorUnitary * R, hF.eigenvalues, .mul Unitary.isUnit_coe hR, ?_, ?_⟩
  · simp [mul_assoc, ← mul_assoc _ _ R]
  · conv_lhs => rw [hF.spectral_theorem]
    simp [mul_assoc, Function.comp_def]

theorem PosSemidef.re_det_le_exp_trace_sub_card (hN : N.PosSemidef) :
    re N.det ≤ Real.exp (re N.trace - Fintype.card n) :=
  calc re N.det = ∏ i, hN.isHermitian.eigenvalues i := by
        rw [hN.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    _ ≤ ∏ i, Real.exp (hN.isHermitian.eigenvalues i - 1) := by
        gcongr with i
        · exact fun i _ ↦ hN.eigenvalues_nonneg i
        · linarith [Real.add_one_le_exp (hN.isHermitian.eigenvalues i - 1)]
    _ = _ := by simp [← Real.exp_sum, hN.isHermitian.trace_eq_sum_eigenvalues]

theorem le_norm_det (hN : 1 ≤ N) : N ≤ algebraMap ℝ _ ‖N.det‖ := by
  have hermitian : N.IsHermitian := (nonneg_iff_posSemidef.1 (zero_le_one.trans hN)).isHermitian
  have one_le (j) : 1 ≤ hermitian.eigenvalues j :=
    (CFC.one_le_iff N).1 hN _ (hermitian.eigenvalues_mem_spectrum_real j)
  rw [le_algebraMap_iff_spectrum_le hermitian, hermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  calc hermitian.eigenvalues i ≤ ∏ j, hermitian.eigenvalues j := by
        simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {i})
          (fun j _ ↦ zero_le_one.trans (one_le j)) fun j _ _ ↦ one_le j
    _ ≤ ‖N.det‖ := by
        simpa [hermitian.det_eq_prod_eigenvalues, ← Finset.abs_prod] using le_abs_self _

theorem PosSemidef.dotProduct_mulVec_le_pow_mul_det {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {c : ℝ}
    (one_le : 1 ≤ c) (le : ∀ v, v ⬝ᵥ v ≤ c * (v ⬝ᵥ Q *ᵥ v)) (v : n → ℝ) :
    v ⬝ᵥ Q *ᵥ v ≤ c ^ Fintype.card n * |Q.det| * (v ⬝ᵥ v) := by
  have large : 1 ≤ c • Q := le_iff.2 <| .of_dotProduct_mulVec_nonneg
    ((hQ.isHermitian.smul (.all _)).sub isHermitian_one) (by simpa [sub_mulVec, smul_mulVec])
  have le_det : c • Q ≤ (c ^ Fintype.card n * |Q.det|) • 1 := by
    simpa [Algebra.algebraMap_eq_smul_one, abs_of_pos (one_pos.trans_le one_le)] using
      le_norm_det large
  calc _ ≤ c * (v ⬝ᵥ Q *ᵥ v) := le_mul_of_one_le_left (hQ.dotProduct_mulVec_nonneg v) one_le
    _ ≤ _ := by simpa [sub_mulVec, smul_mulVec] using (le_iff.1 le_det).dotProduct_mulVec_nonneg v

theorem PosSemidef.re_det_le_prod_diag (hN : N.PosSemidef) : re N.det ≤ ∏ i, re (N i i) := by
  by_cases singular : N.det = 0
  · simpa [singular] using Finset.prod_nonneg fun i _ ↦ (RCLike.nonneg_iff.1 hN.diag_nonneg).1
  have pos (i : n) : 0 < re (N i i) :=
    (RCLike.pos_iff.1 (hN.posDef_iff_det_ne_zero.2 singular).diag_pos).1
  let D : Matrix n n 𝕜 := diagonal fun i ↦ ((√(re (N i i)))⁻¹ : ℝ)
  have sq_eq : D * D = diagonal fun i ↦ (((re (N i i))⁻¹ : ℝ) : 𝕜) := by
    simp only [D, diagonal_mul_diagonal, ← RCLike.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (pos _).le]
  have posSemidef : (D * N * D).PosSemidef := by
    simpa [D, Pi.star_def] using hN.conjTranspose_mul_mul_same D
  have trace_eq : re (D * N * D).trace = Fintype.card n := by
    rw [trace_mul_cycle, sq_eq]
    simp [trace, (pos _).ne', -map_inv₀]
  have det_eq : re (D * N * D).det = (∏ i, re (N i i))⁻¹ * re N.det := by
    rw [det_mul_right_comm, sq_eq, det_mul, det_diagonal, ← RCLike.ofReal_prod,
      RCLike.re_ofReal_mul, Finset.prod_inv_distrib]
  rw [← inv_mul_le_one₀ (Finset.prod_pos fun i _ ↦ pos i)]
  simpa only [trace_eq, det_eq, sub_self,
    Real.exp_zero] using posSemidef.re_det_le_exp_trace_sub_card

theorem PosSemidef.norm_det_le (hN : N.PosSemidef) (le : N ≤ E) : ‖N.det‖ ≤ ‖E.det‖ := by
  obtain zero | ne := eq_or_ne N.det 0
  · simp [zero]
  have hE : E.PosSemidef := nonneg_iff_posSemidef.1 (hN.nonneg.trans le)
  obtain ⟨P, μ, unit, rfl, rfl⟩ :=
    (hN.posDef_iff_det_ne_zero.2 ne).exists_simultaneous_diagonalization hE.isHermitian
  have difference : (diagonal (fun i ↦ (μ i : 𝕜)) - 1).PosSemidef :=
    (IsUnit.posSemidef_star_left_conjugate_iff unit).1 <| by
      simpa [mul_sub, sub_mul] using le_iff.1 le
  have one_le (i) : 1 ≤ ‖(μ i : 𝕜)‖ := by
    have le : (1 : 𝕜) ≤ μ i := by simpa using difference.diag_nonneg (i := i)
    grw [← RCLike.re_le_norm, ← RCLike.re_le_re le, RCLike.one_re]
  rw [det_mul_right_comm, det_mul _ (diagonal _), norm_mul, det_diagonal, norm_prod]
  exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun i _ ↦ one_le i)

end Matrix
