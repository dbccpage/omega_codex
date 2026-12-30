import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.DerivativeCommutator
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RealBracket
set_option autoImplicit false
noncomputable section
open Filter Topology NumberField NormedSpace
open scoped Classical Matrix

namespace ArtinGaloisProofs.DerivationBracketCommutator
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.GaloisConjugateCochains

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

abbrev MatrixFamilyAlgebra : Type := EmbeddingsInPhi D j → Matrix (Fin D.N) (Fin D.N) ℂ

def CoordinatesEquivMatrixFamily : RealLieAlgebraCoordinates D j ≃ₗ[ℝ] MatrixFamilyAlgebra D j where
  toFun Y := fun ι => Matrix.of (Y ι)
  invFun A := fun ι => Matrix.of.symm (A ι)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance finiteDimensional_MA : FiniteDimensional ℝ (MatrixFamilyAlgebra D j) := (CoordinatesEquivMatrixFamily D j).finiteDimensional
instance completeSpace_MA : CompleteSpace (MatrixFamilyAlgebra D j) := FiniteDimensional.complete ℝ _

def CoordinatesContinuousEquiv : RealLieAlgebraCoordinates D j ≃L[ℝ] MatrixFamilyAlgebra D j := (CoordinatesEquivMatrixFamily D j).toContinuousLinearEquiv

def Φc (F : RamanujanSelberg.G D.K D.N → ℂ) (y : RamanujanSelberg.G D.K D.N) (A : MatrixFamilyAlgebra D j) : ℂ := F (y * ex D j ((CoordinatesContinuousEquiv D j).symm A))

def rightExpAction (x : RamanujanSelberg.G D.K D.N) (A : MatrixFamilyAlgebra D j) : RamanujanSelberg.G D.K D.N := x * ex D j ((CoordinatesContinuousEquiv D j).symm A)

theorem hΦc {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (y : RamanujanSelberg.G D.K D.N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φc D j F y) :=
  (hF y).comp (CoordinatesContinuousEquiv D j).symm.contDiff

theorem exp_eval (A : MatrixFamilyAlgebra D j) (i : EmbeddingsInPhi D j) : (exp A) i = exp (A i) :=
  map_exp (Pi.evalRingHom _ i) (continuous_apply i) A

theorem eventually_expAction_eq_log_mul (F : RamanujanSelberg.G D.K D.N → ℂ) (x : RamanujanSelberg.G D.K D.N) (A₀ : MatrixFamilyAlgebra D j) :
    ∀ᶠ p : MatrixFamilyAlgebra D j × MatrixFamilyAlgebra D j in 𝓝 (A₀, 0),
      Φc D j F (rightExpAction D j x p.1) p.2 = Φc D j F (rightExpAction D j x A₀) (lg (exp (-A₀) * exp p.1 * exp p.2)) := by
  have hcont : Continuous (fun p : MatrixFamilyAlgebra D j × MatrixFamilyAlgebra D j => exp (-A₀) * exp p.1 * exp p.2) :=
    (continuous_const.mul (exp_cont.comp continuous_fst)).mul (exp_cont.comp continuous_snd)
  have ht : Tendsto (fun p : MatrixFamilyAlgebra D j × MatrixFamilyAlgebra D j => exp (-A₀) * exp p.1 * exp p.2) (𝓝 (A₀, 0)) (𝓝 1) := by
    have h := hcont.tendsto (A₀, 0)
    have hpt : exp (-A₀) * exp A₀ * exp (0 : MatrixFamilyAlgebra D j) = 1 := by erw [exp_zero, mul_one, exp_neg_mul]
    simp only at h
    rwa [hpt] at h
  filter_upwards [ht.eventually eventually_exp_log_eq_self] with p hp
  unfold Φc rightExpAction
  rw [mul_assoc, mul_assoc]
  congr 2
  apply ex_mul_eq
  intro i
  have hA : exp A₀ * exp (-A₀) = 1 := by
    have h := exp_neg_mul (-A₀)
    rw [neg_neg] at h
    exact h
  have e : exp A₀ * exp (lg (exp (-A₀) * exp p.1 * exp p.2)) = exp p.1 * exp p.2 := by
    erw [hp]
    rw [← mul_assoc, ← mul_assoc, hA, one_mul]
  have := congrFun e i
  rw [Pi.mul_apply, Pi.mul_apply, exp_eval, exp_eval, exp_eval, exp_eval] at this
  exact this.symm

theorem realDeriv_eq_fderiv_chart (F : RamanujanSelberg.G D.K D.N → ℂ) (W : RealLieAlgebraCoordinates D j) (y : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j F W y = fderiv ℝ (Φc D j F y) 0 (CoordinatesContinuousEquiv D j W) := by
  have e : (fun Y' : RealLieAlgebraCoordinates D j => F (y * ex D j Y')) = Φc D j F y ∘ CoordinatesContinuousEquiv D j := by
    funext Y'; simp [Φc]
  unfold rightDerivative₃; rw [e]
  have h := (CoordinatesContinuousEquiv D j).comp_right_fderiv (f := Φc D j F y) (x := (0 : RealLieAlgebraCoordinates D j))
  have h0 : (CoordinatesContinuousEquiv D j) 0 = 0 := (CoordinatesContinuousEquiv D j).map_zero
  calc _ = (fderiv ℝ (Φc D j F y) ((CoordinatesContinuousEquiv D j) 0)) ((CoordinatesContinuousEquiv D j) W) := congrArg (fun L => L W) h
    _ = _ := by rw [h0]

theorem dR_mul_ex_eq_fderiv_comp_TC (F : RamanujanSelberg.G D.K D.N → ℂ) (W : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    (fun Y : RealLieAlgebraCoordinates D j => rightDerivative₃ D j F W (x * ex D j Y)) =
      (fun A => fderiv ℝ (Φc D j F (rightExpAction D j x A)) 0 (CoordinatesContinuousEquiv D j W)) ∘ CoordinatesContinuousEquiv D j := by
  funext Y; simp only [Function.comp_apply, realDeriv_eq_fderiv_chart, rightExpAction, ContinuousLinearEquiv.symm_apply_apply]

theorem smooth_realDeriv {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (W : RealLieAlgebraCoordinates D j) : IsSmoothAtInfinity₂ D j (rightDerivative₃ D j F W) := fun x => by
  rw [dR_mul_ex_eq_fderiv_comp_TC]
  exact (core_smooth (Φc D j F) (rightExpAction D j) (hΦc D j hF) (eventually_expAction_eq_log_mul D j F) x (CoordinatesContinuousEquiv D j W)).comp (CoordinatesContinuousEquiv D j).contDiff

theorem realDeriv_realDeriv_eq_fderiv (F : RamanujanSelberg.G D.K D.N → ℂ) (W W' : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (rightDerivative₃ D j F W) W' x =
      fderiv ℝ (fun A => fderiv ℝ (Φc D j F (rightExpAction D j x A)) 0 (CoordinatesContinuousEquiv D j W)) 0 (CoordinatesContinuousEquiv D j W') := by
  show fderiv ℝ (fun Y' => rightDerivative₃ D j F W (x * ex D j Y')) 0 W' = _
  rw [dR_mul_ex_eq_fderiv_comp_TC]
  have h := (CoordinatesContinuousEquiv D j).comp_right_fderiv
    (f := fun A => fderiv ℝ (Φc D j F (rightExpAction D j x A)) 0 (CoordinatesContinuousEquiv D j W)) (x := (0 : RealLieAlgebraCoordinates D j))
  have h0 : (CoordinatesContinuousEquiv D j) 0 = 0 := (CoordinatesContinuousEquiv D j).map_zero
  calc _ = (fderiv ℝ (fun A => fderiv ℝ (Φc D j F (rightExpAction D j x A)) 0 (CoordinatesContinuousEquiv D j W)) ((CoordinatesContinuousEquiv D j) 0)) ((CoordinatesContinuousEquiv D j) W') :=
        congrArg (fun L => L W') h
    _ = _ := by rw [h0]

theorem actc_eq_self_of_eq_zero (x : RamanujanSelberg.G D.K D.N) (z : MatrixFamilyAlgebra D j) (hz : z = 0) : rightExpAction D j x z = x := by
  subst hz; simp [rightExpAction, ex_zero]

theorem TC_bR_eq_commutator (U V : RealLieAlgebraCoordinates D j) : CoordinatesContinuousEquiv D j (bR D j U V) = CoordinatesContinuousEquiv D j U * CoordinatesContinuousEquiv D j V - CoordinatesContinuousEquiv D j V * CoordinatesContinuousEquiv D j U := rfl

theorem dR_commutator_eq_dR_bR {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (W W' : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (rightDerivative₃ D j F W) W' x - rightDerivative₃ D j (rightDerivative₃ D j F W') W x = rightDerivative₃ D j F (bR D j W' W) x := by
  have h := fderiv_commutator_eq_fderiv_bracket (Φc D j F) (rightExpAction D j) (hΦc D j hF) (eventually_expAction_eq_log_mul D j F) x (CoordinatesContinuousEquiv D j W) (CoordinatesContinuousEquiv D j W')
  rw [realDeriv_realDeriv_eq_fderiv, realDeriv_realDeriv_eq_fderiv]
  refine h.trans ?_
  rw [realDeriv_eq_fderiv_chart, TC_bR_eq_commutator, actc_eq_self_of_eq_zero D j x _ rfl]
  rfl

end ArtinGaloisProofs.DerivationBracketCommutator
