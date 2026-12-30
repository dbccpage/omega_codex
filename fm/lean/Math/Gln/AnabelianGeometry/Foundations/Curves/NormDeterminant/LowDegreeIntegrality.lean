import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.BaseChange

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

section
variable {F K Ω : Type} [Field F] [Field K] [Algebra F K] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] {ι : Type}
  [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F K) (O : ValuationSubring Ω) {m : ℕ} (e : Fin m → K)

theorem coeff_det_leftMulMatrix_mem_of_integral
    (hz : ∀ i, ((algebraMap F K).comp (O.comap (algebraMap F Ω)).subtype).IsIntegralElem (e i))
    (α : Fin m →₀ ℕ) :
    algebraMap F Ω ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) ∈ O := by
  rw [← coeff_det_oneAddGenericMatrix_leftMulMatrixOver]
  exact coeff_det_oneAddGenericMatrix_mem O _ (fun i j => leftMulMatrixOver_mul_comm b _ _) (fun i => isIntegral_leftMulMatrixOver b O _ (hz i)) α

omit [IsAlgClosed Ω] in
theorem leftMulMatrixOver_algebraMap (c : F) : leftMulMatrixOver (Ω := Ω) b (algebraMap F K c) = algebraMap F Ω c • (1 : Matrix ι ι Ω) := by
  ext i j
  simp only [leftMulMatrixOver, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem coeff_det_leftMulMatrix_mem_of_pole_bound (t : F) (u : Ω) (s μ : ℕ) (htn : t ≠ 0) (hu : u ^ μ = algebraMap F Ω t)
    (ht : O.valuation (algebraMap F Ω t) < 1)
    (hunif : ∀ y : F, algebraMap F Ω y ∉ O → algebraMap F Ω (y * t)⁻¹ ∈ O)
    (hz : ∀ i, ((algebraMap F K).comp (O.comap (algebraMap F Ω)).subtype).IsIntegralElem
      (algebraMap F K t ^ s * e i ^ μ))
    (α : Fin m →₀ ℕ) (hα : s * α.degree < μ) :
    algebraMap F Ω ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) ∈ O := by
  have hμ : 0 < μ := by omega
  have hN : ∀ i, IsIntegral O (u ^ s • leftMulMatrixOver (Ω := Ω) b (e i)) := by
    intro i
    refine IsIntegral.of_pow hμ ?_
    have := isIntegral_leftMulMatrixOver b O _ (hz i)
    convert this using 1
    rw [smul_pow, map_mul, map_pow, map_pow, leftMulMatrixOver_algebraMap, smul_pow, one_pow, ← pow_mul, mul_comm s μ,
      pow_mul, hu, smul_mul_assoc, one_mul]
  have h1 := pow_mul_coeff_det_oneAddGenericMatrix_mem O _ (fun i j => leftMulMatrixOver_mul_comm b _ _) (u ^ s) hN α
  rw [coeff_det_oneAddGenericMatrix_leftMulMatrixOver, ← pow_mul] at h1
  refine mem_of_pow_mul_mem_of_lt O (algebraMap F Ω t) u _ μ (s * α.degree) hu
    ((map_ne_zero _).2 htn) ht (fun hc => ?_) hα h1
  have := hunif _ hc
  rwa [map_inv₀, map_mul] at this

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
