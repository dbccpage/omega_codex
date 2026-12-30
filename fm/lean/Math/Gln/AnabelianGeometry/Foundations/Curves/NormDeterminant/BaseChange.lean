import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.Scaling
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.FractionalPoleBound

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

section
variable {F K Ω : Type} [Field F] [Field K] [Algebra F K] [Field Ω] [Algebra F Ω] {ι : Type} [Fintype ι]
  [DecidableEq ι] (b : Module.Basis ι F K)

def leftMulMatrixOver : K →+* Matrix ι ι Ω :=
  (algebraMap F Ω).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom

theorem leftMulMatrixOver_mul_comm (x y : K) : leftMulMatrixOver (Ω := Ω) b x * leftMulMatrixOver b y = leftMulMatrixOver b y * leftMulMatrixOver b x := by
  rw [← map_mul, mul_comm, map_mul]

def comapValuationInclusion₃ (O : ValuationSubring Ω) : O.comap (algebraMap F Ω) →+* O :=
  ((algebraMap F Ω).comp (O.comap (algebraMap F Ω)).subtype).codRestrict O.toSubring fun a => a.2

theorem isIntegral_leftMulMatrixOver (O : ValuationSubring Ω) (z : K)
    (hz : ((algebraMap F K).comp (O.comap (algebraMap F Ω)).subtype).IsIntegralElem z) :
    IsIntegral O (leftMulMatrixOver (Ω := Ω) b z) := by
  let _ : Algebra (O.comap (algebraMap F Ω)) K := ((algebraMap F K).comp (O.comap (algebraMap F Ω)).subtype).toAlgebra
  refine IsIntegral.map_of_comp_eq (comapValuationInclusion₃ O) (leftMulMatrixOver (Ω := Ω) b) ?_ (a := z) hz
  ext r i j
  simp only [RingHom.comp_apply, leftMulMatrixOver, RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [show algebraMap (O.comap (algebraMap F Ω)) K r = algebraMap F K (r : F) from rfl, AlgHom.commutes]
  rw [Matrix.algebraMap_matrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp [comapValuationInclusion₃] <;> rfl

theorem coeff_det_oneAddGenericMatrix_leftMulMatrixOver {m : ℕ} (e : Fin m → K) (α : Fin m →₀ ℕ) :
    (oneAddGenericMatrix (fun i => leftMulMatrixOver (Ω := Ω) b (e i))).det.coeff α =
      algebraMap F Ω ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) := by
  have : oneAddGenericMatrix (fun i => leftMulMatrixOver (Ω := Ω) b (e i)) =
      (MvPolynomial.map (algebraMap F Ω)).mapMatrix (oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))) := by
    ext a c
    simp [oneAddGenericMatrix, leftMulMatrixOver, Matrix.one_apply, Matrix.sum_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, ← RingHom.map_det, CompatibilityTheory.MvPolynomial.coeff_map]

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
