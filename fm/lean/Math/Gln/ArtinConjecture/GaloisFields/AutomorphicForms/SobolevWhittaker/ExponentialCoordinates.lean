import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.CubeImageMeasure
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.Statement
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Matrix.Norms.Operator Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

abbrev ComplexPlaceMatrices (k : Type) [Field k] [NumberField k] (r : ℕ) := AutomorphicRepresentationsGL.CP k → Matrix (Fin r) (Fin r) ℂ
def OneParameterSubgroup (a : LieAlgebraBasisIndex k r) (s : ℝ) : ComplexPlaceMatrices k r := fun w => if a.1 = w.1 then NormedSpace.exp (s • a.X) else 1
def GeneratorTangentVector (a : LieAlgebraBasisIndex k r) : ComplexPlaceMatrices k r := fun w => if a.1 = w.1 then a.X else 0
def OneParameterProduct : List (LieAlgebraBasisIndex k r) → (LieAlgebraBasisIndex k r → ℝ) → ComplexPlaceMatrices k r
  | [], _ => 1
  | a :: l, t => OneParameterSubgroup a (t a) * OneParameterProduct l t
def OneParameterProductDeriv : List (LieAlgebraBasisIndex k r) → (LieAlgebraBasisIndex k r → ℝ) →L[ℝ] ComplexPlaceMatrices k r
  | [] => 0
  | a :: l => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LieAlgebraBasisIndex k r => ℝ) a).smulRight (GeneratorTangentVector a) + OneParameterProductDeriv l

theorem Ea_zero_eq_one (a : LieAlgebraBasisIndex k r) : OneParameterSubgroup a 0 = 1 := by
  funext w; simp [OneParameterSubgroup, NormedSpace.exp_zero]

theorem Gl_zero : ∀ l : List (LieAlgebraBasisIndex k r), OneParameterProduct l 0 = 1
  | [] => rfl
  | a :: l => by simp [OneParameterProduct, Ea_zero_eq_one, Gl_zero l]

theorem hasStrictDerivAt_Ea (a : LieAlgebraBasisIndex k r) (s : ℝ) :
    HasStrictDerivAt (OneParameterSubgroup a) (fun w => if a.1 = w.1 then NormedSpace.exp (s • a.X) * a.X else 0) s := by
  refine hasStrictDerivAt_pi.2 fun w => ?_
  by_cases h : a.1 = w.1
  · have e1 : (fun s : ℝ => OneParameterSubgroup a s w) = fun s => NormedSpace.exp (s • a.X) := funext fun s => by simp [OneParameterSubgroup, h]
    rw [e1, if_pos h]
    exact hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) a.X s
  · have e1 : (fun s : ℝ => OneParameterSubgroup a s w) = fun _ => 1 := funext fun s => by simp [OneParameterSubgroup, h]
    rw [e1, if_neg h]
    exact hasStrictDerivAt_const s 1

set_option synthInstance.maxHeartbeats 400000 in
theorem Gl_deriv : ∀ l : List (LieAlgebraBasisIndex k r), HasStrictFDerivAt (OneParameterProduct l) (OneParameterProductDeriv l) 0
  | [] => by
      show HasStrictFDerivAt (fun _ => (1 : ComplexPlaceMatrices k r)) 0 0
      exact hasStrictFDerivAt_const _ _
  | a :: l => by
      have h1 : HasStrictFDerivAt (fun t : LieAlgebraBasisIndex k r → ℝ => OneParameterSubgroup a (t a))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LieAlgebraBasisIndex k r => ℝ) a).smulRight (GeneratorTangentVector a)) 0 := by
        have := (hasStrictDerivAt_Ea a ((0 : LieAlgebraBasisIndex k r → ℝ) a)).hasStrictFDerivAt.comp (0 : LieAlgebraBasisIndex k r → ℝ)
          (hasStrictFDerivAt_apply (𝕜 := ℝ) a (0 : LieAlgebraBasisIndex k r → ℝ))
        refine this.congr_fderiv ?_
        ext t w i j
        simp only [Pi.zero_apply, zero_smul, NormedSpace.exp_zero, one_mul]
        rfl
      have h2 := h1.mul' (Gl_deriv l)
      show HasStrictFDerivAt ((fun t : LieAlgebraBasisIndex k r → ℝ => OneParameterSubgroup a (t a)) * OneParameterProduct l) _ 0
      refine h2.congr_fderiv ?_
      ext t w i j
      rw [Pi.zero_apply, Ea_zero_eq_one, Gl_zero]
      show ((1 : ComplexPlaceMatrices k r) * OneParameterProductDeriv l t +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LieAlgebraBasisIndex k r => ℝ) a).smulRight (GeneratorTangentVector a) t * (1 : ComplexPlaceMatrices k r)) w i j = _
      rw [mul_one, one_mul, add_comm]
      rfl

end ArtinGaloisProofs.WhittakerSobolevBound
