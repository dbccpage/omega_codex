import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem gvM_gvI (d : AD l ka K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K)
    (V : B.HPlace ka K) : ballTriangularMatrix d D ξ V * ballTriangularMatrixInv d D ξ V = 1 := by
  have h : (d.pi V : K) ≠ 0 := Units.ne_zero _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ballTriangularMatrix, ballTriangularMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg] <;> field_simp <;> ring

theorem intGL_mul {V : B.HPlace ka K} {M N : Matrix (Fin 2) (Fin 2) K}
    (hM : IsIntegralUnitDetAtPlace V M) (hN : IsIntegralUnitDetAtPlace V N) : IsIntegralUnitDetAtPlace V (M * N) := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact V.1.add_mem _ _ (V.1.mul_mem _ _ (hM.1 i 0) (hN.1 0 j))
      (V.1.mul_mem _ _ (hM.1 i 1) (hN.1 1 j))
  · rw [Matrix.det_mul, map_mul, hM.2, hN.2, one_mul]

theorem relComp_holds : RelComp := by
  intro l _ ka K _ _ _ d ga ga' D D' D'' ξ ξ' ξ'' h1 h2 V
  obtain ⟨c, hc⟩ := h1 V
  obtain ⟨c', hc'⟩ := h2 V
  refine ⟨c' * c, ?_⟩
  have key : ((c' * c : Kˣ) : K) • (ballTriangularMatrixInv d D'' ξ'' V * (ga' * ga) * ballTriangularMatrix d D ξ V) =
      ((c' : K) • (ballTriangularMatrixInv d D'' ξ'' V * ga' * ballTriangularMatrix d D' ξ' V)) *
        ((c : K) • (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]
    congr 1
    rw [show ballTriangularMatrixInv d D'' ξ'' V * ga' * ballTriangularMatrix d D' ξ' V * (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V) =
        ballTriangularMatrixInv d D'' ξ'' V * ga' * (ballTriangularMatrix d D' ξ' V * ballTriangularMatrixInv d D' ξ' V) * ga * ballTriangularMatrix d D ξ V by
      simp only [Matrix.mul_assoc], gvM_gvI, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [key]
  exact intGL_mul hc' hc

theorem relScal_holds : RelScal := by
  intro l _ ka K _ _ _ d ga c D D' ξ ξ' hc h V
  obtain ⟨c0, h0⟩ := h V
  refine ⟨c0 * (Units.mk0 c hc)⁻¹, ?_⟩
  convert h0 using 1
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  simp [hc]

end FunctionFieldLFunctionRoots
end G
end PadicSections
