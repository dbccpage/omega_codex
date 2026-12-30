import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.BallRelation.Composition

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem gvI_gvM (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K)
    (V : B.HPlace ka K) : ballTriangularMatrixInv d D ξ V * ballTriangularMatrix d D ξ V = 1 := by
  have h : (d.pi V : K) ≠ 0 := Units.ne_zero _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ballTriangularMatrix, ballTriangularMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg] <;> field_simp <;> ring

theorem intGL_inv {V : B.HPlace ka K} {N : Matrix (Fin 2) (Fin 2) K}
    (hN : IsIntegralUnitDetAtPlace V N) : IsIntegralUnitDetAtPlace V N⁻¹ := by
  have hd0 : N.det ≠ 0 := by
    intro h0; have := hN.2; rw [h0, map_zero] at this; exact zero_ne_one this
  have hdi : N.det⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, hN.2, inv_one]
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_two,
      smul_eq_mul]
    apply V.1.mul_mem _ _ hdi
    fin_cases i <;> fin_cases j <;> simp
    · exact hN.1 1 1
    · exact hN.1 0 1
    · exact hN.1 1 0
    · exact hN.1 0 0
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, hN.2, inv_one]

theorem relInv_holds : RelInv := by
  intro l _ ka K _ _ _ d ga ga' c D D' ξ ξ' hc hga h V
  obtain ⟨c0, hN⟩ := h V
  set N := ((c0 : Kˣ) : K) • (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V) with hNdef
  set X := ballTriangularMatrixInv d D ξ V * ga' * ballTriangularMatrix d D' ξ' V with hXdef
  have hd0 : N.det ≠ 0 := by
    intro h0; have := hN.2; rw [h0, map_zero] at this; exact zero_ne_one this
  have hXY : X * (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [hXdef, show ballTriangularMatrixInv d D ξ V * ga' * ballTriangularMatrix d D' ξ' V * (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V) =
        ballTriangularMatrixInv d D ξ V * ga' * (ballTriangularMatrix d D' ξ' V * ballTriangularMatrixInv d D' ξ' V) * ga * ballTriangularMatrix d D ξ V by
      simp only [Matrix.mul_assoc], gvM_gvI, Matrix.mul_one,
      show ballTriangularMatrixInv d D ξ V * ga' * ga * ballTriangularMatrix d D ξ V = ballTriangularMatrixInv d D ξ V * (ga' * ga) * ballTriangularMatrix d D ξ V by
        simp only [Matrix.mul_assoc],
      hga, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, gvI_gvM]
  have hXN : X * N = ((c0 : K) * c) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [hNdef, Matrix.mul_smul, hXY, smul_smul]
  have hX : X = ((c0 : K) * c) • N⁻¹ := by
    rw [← Matrix.mul_nonsing_inv_cancel_right N X (isUnit_iff_ne_zero.2 hd0), hXN,
      Matrix.smul_mul, Matrix.one_mul]
  have hc0 : (c0 : K) ≠ 0 := Units.ne_zero _
  refine ⟨(Units.mk0 ((c0 : K) * c) (mul_ne_zero hc0 hc))⁻¹, ?_⟩
  rw [hX, smul_smul]
  convert intGL_inv hN using 1
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (mul_ne_zero hc0 hc), one_smul]

end FunctionFieldLFunctionRoots
end G
end PadicSections
