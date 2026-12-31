import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DifferentialSquareZero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RightDerivativeBracket
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace ArtinGaloisProofs.DerivationBracketCommutator
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.GaloisConjugateCochains

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem smooth_complexDeriv {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (Z : ComplexLieAlgebraCoordinates D) : IsSmoothAtInfinity₂ D j (dC D j F Z) := fun x =>
  (smooth_realDeriv D j hF (Y1 D j Z) x).add (contDiff_const.mul (smooth_realDeriv D j hF (Y2 D j Z) x))

theorem realDeriv_add_const_mul {F G : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (hG : IsSmoothAtInfinity₂ D j G) (c : ℂ) (W : RealLieAlgebraCoordinates D j)
    (x : RamanujanSelberg.G D.K D.N) : rightDerivative₃ D j (fun y => F y + c * G y) W x = rightDerivative₃ D j F W x + c * rightDerivative₃ D j G W x := by
  unfold rightDerivative₃
  have h1 : DifferentiableAt ℝ (fun Y => F (x * ex D j Y)) 0 := (hF x).differentiable (by norm_num) 0
  have h2 : DifferentiableAt ℝ (fun Y => G (x * ex D j Y)) 0 := (hG x).differentiable (by norm_num) 0
  show fderiv ℝ (fun Y => F (x * ex D j Y) + c * G (x * ex D j Y)) 0 W = _
  have h : HasFDerivAt (fun Y => F (x * ex D j Y) + c * G (x * ex D j Y)) _ 0 :=
    h1.hasFDerivAt.add (h2.hasFDerivAt.const_mul c)
  rw [h.fderiv]
  simp

theorem dR_sub_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (U V : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j F (U - V) x = rightDerivative₃ D j F U x - rightDerivative₃ D j F V x := by
  unfold rightDerivative₃; exact map_sub _ _ _

theorem realDeriv_add_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (U V : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j F (U + V) x = rightDerivative₃ D j F U x + rightDerivative₃ D j F V x := by
  unfold rightDerivative₃; exact map_add _ _ _

theorem dR_dC_eq_add_I_mul {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (Z : ComplexLieAlgebraCoordinates D) (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (dC D j F Z) W x = rightDerivative₃ D j (rightDerivative₃ D j F (Y1 D j Z)) W x + Complex.I * rightDerivative₃ D j (rightDerivative₃ D j F (Y2 D j Z)) W x :=
  realDeriv_add_const_mul D j (smooth_realDeriv D j hF _) (smooth_realDeriv D j hF _) Complex.I W x

theorem dC_commutator_eq_dC_brk {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (Z Z' : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (dC D j F Z') Z x - dC D j (dC D j F Z) Z' x = dC D j F (complexLieBracket D Z Z') x := by
  show rightDerivative₃ D j (dC D j F Z') (Y1 D j Z) x + Complex.I * rightDerivative₃ D j (dC D j F Z') (Y2 D j Z) x -
    (rightDerivative₃ D j (dC D j F Z) (Y1 D j Z') x + Complex.I * rightDerivative₃ D j (dC D j F Z) (Y2 D j Z') x) =
    rightDerivative₃ D j F (Y1 D j (complexLieBracket D Z Z')) x + Complex.I * rightDerivative₃ D j F (Y2 D j (complexLieBracket D Z Z')) x
  rw [dR_dC_eq_add_I_mul D j hF, dR_dC_eq_add_I_mul D j hF, dR_dC_eq_add_I_mul D j hF, dR_dC_eq_add_I_mul D j hF, Y1_bracket, Y2_bracket, dR_sub_direction, realDeriv_add_direction]
  have h1 := dR_commutator_eq_dR_bR D j hF (Y1 D j Z') (Y1 D j Z) x
  have h2 := dR_commutator_eq_dR_bR D j hF (Y2 D j Z') (Y2 D j Z) x
  have h3 := dR_commutator_eq_dR_bR D j hF (Y2 D j Z') (Y1 D j Z) x
  have h4 := dR_commutator_eq_dR_bR D j hF (Y1 D j Z') (Y2 D j Z) x
  linear_combination h1 + Complex.I * h3 + Complex.I * h4 + Complex.I * Complex.I * h2 +
    rightDerivative₃ D j F (bR D j (Y2 D j Z) (Y2 D j Z')) x * Complex.I_mul_I

theorem star_eq_re_sub_im_mul_I (c : ℂ) : star c = (c.re : ℂ) - c.im * Complex.I :=
  Complex.ext (by simp) (by simp)

theorem complex_sub_div_two_expand (r m a b : ℂ) : ((r + m * Complex.I) * a - (r - m * Complex.I) * b) / 2 =
    r * ((a - b) / 2) - m * ((a + b) / (2 * Complex.I)) := by
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem complex_add_div_two_I_expand (r m a b : ℂ) : ((r + m * Complex.I) * a + (r - m * Complex.I) * b) / (2 * Complex.I) =
    r * ((a + b) / (2 * Complex.I)) + m * ((a - b) / 2) := by
  field_simp
  ring_nf

theorem mul_sub_star_mul_div_two (c a b : ℂ) : (c * a - star c * b) / 2 =
    (c.re : ℂ) * ((a - b) / 2) - (c.im : ℂ) * ((a + b) / (2 * Complex.I)) := by
  have h := complex_sub_div_two_expand c.re c.im a b
  rw [← star_eq_re_sub_im_mul_I, Complex.re_add_im] at h
  exact h

theorem mul_add_star_mul_div_two_I (c a b : ℂ) : (c * a + star c * b) / (2 * Complex.I) =
    (c.re : ℂ) * ((a + b) / (2 * Complex.I)) + (c.im : ℂ) * ((a - b) / 2) := by
  have h := complex_add_div_two_I_expand c.re c.im a b
  rw [← star_eq_re_sub_im_mul_I, Complex.re_add_im] at h
  exact h

theorem Y1_add (Z Z' : ComplexLieAlgebraCoordinates D) : Y1 D j (Z + Z') = Y1 D j Z + Y1 D j Z' := by
  funext ι p q
  simp only [Y1, Pi.add_apply, Matrix.conjTranspose_add, Matrix.add_apply, Matrix.sub_apply]
  ring

theorem Y2_add (Z Z' : ComplexLieAlgebraCoordinates D) : Y2 D j (Z + Z') = Y2 D j Z + Y2 D j Z' := by
  funext ι p q
  simp only [Y2, Pi.add_apply, Matrix.conjTranspose_add, Matrix.add_apply]
  ring

theorem Y1_complex_smul (c : ℂ) (Z : ComplexLieAlgebraCoordinates D) : Y1 D j (c • Z) = c.re • Y1 D j Z - c.im • Y2 D j Z := by
  funext ι p q
  simp only [Y1, Y2, Pi.smul_apply, Pi.sub_apply, Matrix.conjTranspose_smul, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul, Complex.real_smul]
  exact mul_sub_star_mul_div_two c _ _

theorem Y2_smul (c : ℂ) (Z : ComplexLieAlgebraCoordinates D) : Y2 D j (c • Z) = c.re • Y2 D j Z + c.im • Y1 D j Z := by
  funext ι p q
  simp only [Y1, Y2, Pi.smul_apply, Pi.add_apply, Matrix.conjTranspose_smul, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul, Complex.real_smul]
  exact mul_add_star_mul_div_two_I c _ _

theorem dR_real_smul_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (r : ℝ) (U : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j F (r • U) x = (r : ℂ) * rightDerivative₃ D j F U x := by
  unfold rightDerivative₃; rw [map_smul, Complex.real_smul]

theorem complexDeriv_add_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (Z Z' : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j F (Z + Z') x = dC D j F Z x + dC D j F Z' x := by
  unfold dC; rw [Y1_add, Y2_add, realDeriv_add_direction, realDeriv_add_direction]; ring

theorem complexDeriv_smul_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (c : ℂ) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j F (c • Z) x = c * dC D j F Z x := by
  unfold dC
  rw [Y1_complex_smul, Y2_smul, dR_sub_direction, realDeriv_add_direction, dR_real_smul_direction, dR_real_smul_direction, dR_real_smul_direction, dR_real_smul_direction]
  conv_rhs => rw [← Complex.re_add_im c]
  ring_nf
  rw [Complex.I_sq]
  ring

end ArtinGaloisProofs.DerivationBracketCommutator

theorem ArtinGalois.HarmonicFormComparison.lieDerivativeCommutator_holds : ArtinGalois.HarmonicFormComparison.LieDerivativeCommutator := by
  unfold ArtinGalois.HarmonicFormComparison.LieDerivativeCommutator
  intro B D j F hF Z Z'
  exact ⟨ArtinGaloisProofs.DerivationBracketCommutator.smooth_complexDeriv D j hF Z, fun x => ArtinGaloisProofs.DerivationBracketCommutator.dC_commutator_eq_dC_brk D j hF Z Z' x⟩

theorem ArtinGalois.HarmonicFormComparison.lieDerivativeLinearCommutator_holds : ArtinGalois.HarmonicFormComparison.LieDerivativeLinearCommutator := by
  unfold ArtinGalois.HarmonicFormComparison.LieDerivativeLinearCommutator
  intro B D j F hF Z Z'
  exact ⟨ArtinGaloisProofs.DerivationBracketCommutator.smooth_complexDeriv D j hF Z, fun x => ArtinGaloisProofs.DerivationBracketCommutator.complexDeriv_add_direction D j F Z Z' x,
    fun c x => ArtinGaloisProofs.DerivationBracketCommutator.complexDeriv_smul_direction D j F c Z x, fun x => ArtinGaloisProofs.DerivationBracketCommutator.dC_commutator_eq_dC_brk D j hF Z Z' x⟩
