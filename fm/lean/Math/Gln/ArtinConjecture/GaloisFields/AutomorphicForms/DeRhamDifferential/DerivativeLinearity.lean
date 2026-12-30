import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.AdjointEquivariance
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem hasFDerivAt_mul_ex_of_smooth {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (x : RamanujanSelberg.G D.K D.N) :
    HasFDerivAt (fun Y' : RealLieAlgebraCoordinates D j => F (x * ex D j Y')) (fderiv ℝ (fun Y' : RealLieAlgebraCoordinates D j => F (x * ex D j Y')) 0) 0 :=
  ((hF x).differentiable (by simp) 0).hasFDerivAt

theorem realDeriv_fun_add {F G : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (hG : IsSmoothAtInfinity₂ D j G) (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (fun y => F y + G y) W x = rightDerivative₃ D j F W x + rightDerivative₃ D j G W x := by
  unfold rightDerivative₃
  have h := (hasFDerivAt_mul_ex_of_smooth D j hF x).add (hasFDerivAt_mul_ex_of_smooth D j hG x)
  rw [show (fun Y' : RealLieAlgebraCoordinates D j => (fun y => F y + G y) (x * ex D j Y')) =
    (fun Y' : RealLieAlgebraCoordinates D j => F (x * ex D j Y')) + (fun Y' : RealLieAlgebraCoordinates D j => G (x * ex D j Y')) from rfl, h.fderiv]; rfl

theorem realDeriv_const_mul {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (c : ℂ) (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (fun y => c * F y) W x = c * rightDerivative₃ D j F W x := by
  unfold rightDerivative₃
  rw [((hasFDerivAt_mul_ex_of_smooth D j hF x).const_mul c).fderiv]; rfl

theorem realDeriv_const_zero (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) : rightDerivative₃ D j (fun _ => 0) W x = 0 := by
  unfold rightDerivative₃; simp

theorem dR_add_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (W W' : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j F (W + W') x = rightDerivative₃ D j F W x + rightDerivative₃ D j F W' x := by
  unfold rightDerivative₃; rw [map_add]

theorem dR_smul_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (a : ℝ) (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j F (a • W) x = a * rightDerivative₃ D j F W x := by
  unfold rightDerivative₃; rw [map_smul, Complex.real_smul]

theorem complexDeriv_fun_add {F G : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (hG : IsSmoothAtInfinity₂ D j G) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => F y + G y) Z x = dC D j F Z x + dC D j G Z x := by
  unfold dC; rw [realDeriv_fun_add D j hF hG, realDeriv_fun_add D j hF hG]; ring

theorem complexDeriv_const_mul {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (c : ℂ) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => c * F y) Z x = c * dC D j F Z x := by
  unfold dC; rw [realDeriv_const_mul D j hF, realDeriv_const_mul D j hF]; ring

theorem dC_zero_fun (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) : dC D j (fun _ => 0) Z x = 0 := by
  unfold dC; rw [realDeriv_const_zero, realDeriv_const_zero]; ring

theorem dC_add_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (Z Z' : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j F (Z + Z') x = dC D j F Z x + dC D j F Z' x := by
  have h1 : Y1 D j (Z + Z') = Y1 D j Z + Y1 D j Z' := by
    funext ι a b; simp [Y1, Matrix.conjTranspose_apply]; ring
  have h2 : Y2 D j (Z + Z') = Y2 D j Z + Y2 D j Z' := by
    funext ι a b; simp [Y2, Matrix.conjTranspose_apply]; ring
  unfold dC; rw [h1, h2, dR_add_direction, dR_add_direction]; ring

theorem dC_smul_direction (F : RamanujanSelberg.G D.K D.N → ℂ) (c : ℂ) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j F (c • Z) x = c * dC D j F Z x := by
  have h1 : Y1 D j (c • Z) = c.re • Y1 D j Z - c.im • Y2 D j Z := by
    funext ι a b
    simp only [Y1, Y2, Pi.smul_apply, Pi.sub_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, star_mul', Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    field_simp
    ring_nf
    try simp only [Complex.I_sq]
    try ring
  have h2 : Y2 D j (c • Z) = c.re • Y2 D j Z + c.im • Y1 D j Z := by
    funext ι a b
    simp only [Y1, Y2, Pi.smul_apply, Pi.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, star_mul', Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    field_simp
    ring_nf
    try simp only [Complex.I_sq]
    try ring
  unfold dC
  rw [h1, h2, sub_eq_add_neg, ← neg_smul, dR_add_direction, dR_add_direction, dR_smul_direction, dR_smul_direction, dR_smul_direction, dR_smul_direction]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end ArtinGaloisProofs.drd
