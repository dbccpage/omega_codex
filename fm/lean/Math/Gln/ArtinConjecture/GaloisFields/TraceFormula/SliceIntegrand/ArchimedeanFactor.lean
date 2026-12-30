import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.DerivativeExpansion
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ComplexPlaceBound
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ}

def hq (p : ℝ) (B : Matrix (Fin N) (Fin N) ℂ) : ℂ := ((Complex.normSq B.det ^ p : ℝ) : ℂ)

def ArchimedeanDeterminantFactor (p : ℝ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (S B : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  hq p B * Φ (B⁻¹ * S * B.map star)

theorem contDiff_matrix_det₃ : ContDiff ℝ ∞ (fun B : Matrix (Fin N) (Fin N) ℂ => B.det) := by
  have e : (fun B : Matrix (Fin N) (Fin N) ℂ => B.det) =
      fun B => ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, B (σ i) i := by
    funext B; rw [Matrix.det_apply']
  rw [e]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Fin N → ℂ) (σ i))

theorem contDiff_normSq_det : ContDiff ℝ ∞ (fun B : Matrix (Fin N) (Fin N) ℂ => Complex.normSq B.det) := by
  have e : (fun B : Matrix (Fin N) (Fin N) ℂ => Complex.normSq B.det) =
      fun B => (B.det).re * (B.det).re + (B.det).im * (B.det).im := by
    funext B; rw [Complex.normSq_apply]
  rw [e]
  have hr : ContDiff ℝ ∞ (fun B : Matrix (Fin N) (Fin N) ℂ => (B.det).re) := Complex.reCLM.contDiff.comp contDiff_matrix_det₃
  have hi : ContDiff ℝ ∞ (fun B : Matrix (Fin N) (Fin N) ℂ => (B.det).im) := Complex.imCLM.contDiff.comp contDiff_matrix_det₃
  exact (hr.mul hr).add (hi.mul hi)

theorem contDiffOn_hq (p : ℝ) : ContDiffOn ℝ ∞ (hq (N := N) p) (invertibleMatrices₂ N) := by
  intro B hB
  have hne : Complex.normSq B.det ≠ 0 := Complex.normSq_eq_zero.not.2 (IsUnit.ne_zero hB)
  have h1 : ContDiffAt ℝ ∞ (fun B : Matrix (Fin N) (Fin N) ℂ => Complex.normSq B.det ^ p) B :=
    (contDiff_normSq_det.contDiffAt).rpow_const_of_ne hne
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp B h1).contDiffWithinAt

theorem detPower_mul (p : ℝ) (B Z : Matrix (Fin N) (Fin N) ℂ) : hq p (B * Z) = hq p B * hq p Z := by
  unfold hq
  rw [Matrix.det_mul, Complex.normSq_mul, Real.mul_rpow (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    Complex.ofReal_mul]

theorem Ew_mul_eq_hq_mul_Ew (p : ℝ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (S B Z : Matrix (Fin N) (Fin N) ℂ) :
    ArchimedeanDeterminantFactor p Φ S (B * Z) = hq p B * ArchimedeanDeterminantFactor p Φ (B⁻¹ * S * B.map star) Z := by
  unfold ArchimedeanDeterminantFactor
  rw [detPower_mul, Matrix.mul_inv_rev, map_star_mul]
  simp only [Matrix.mul_assoc]; ring

theorem iteratedRightLieDeriv_left (B : Matrix (Fin N) (Fin N) ℂ) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    ∀ l : List (Matrix (Fin N) (Fin N) ℂ), iteratedRightLieDeriv l (fun Z => f (B * Z)) = fun Z => iteratedRightLieDeriv l f (B * Z) := by
  intro l
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext Z
    show rightLieDeriv X (iteratedRightLieDeriv l fun Z => f (B * Z)) Z = rightLieDeriv X (iteratedRightLieDeriv l f) (B * Z)
    rw [ih]; unfold rightLieDeriv; simp only [Matrix.mul_assoc]

theorem iteratedRightLieDeriv_const_mul (c : ℂ) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) :
    ∀ l : List (Matrix (Fin N) (Fin N) ℂ), iteratedRightLieDeriv l (fun Z => c * f Z) = fun Z => c * iteratedRightLieDeriv l f Z := by
  intro l
  induction l with
  | nil => rfl
  | cons X l ih =>
    funext Z
    show rightLieDeriv X (iteratedRightLieDeriv l fun Z => c * f Z) Z = c * rightLieDeriv X (iteratedRightLieDeriv l f) Z
    rw [ih]; unfold rightLieDeriv
    rw [deriv_const_mul_field']

theorem iteratedRightLieDeriv_Ew_eq_hq_mul (p : ℝ) (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (S B : Matrix (Fin N) (Fin N) ℂ)
    (l : List (Matrix (Fin N) (Fin N) ℂ)) :
    iteratedRightLieDeriv l (ArchimedeanDeterminantFactor p Φ S) B = hq p B * iteratedRightLieDeriv l (ArchimedeanDeterminantFactor p Φ (B⁻¹ * S * B.map star)) 1 := by
  have e : (fun Z => ArchimedeanDeterminantFactor p Φ S (B * Z)) = fun Z => hq p B * ArchimedeanDeterminantFactor p Φ (B⁻¹ * S * B.map star) Z :=
    funext fun Z => Ew_mul_eq_hq_mul_Ew p Φ S B Z
  have h1 := congrFun (iteratedRightLieDeriv_left B (ArchimedeanDeterminantFactor p Φ S) l) 1
  rw [Matrix.mul_one] at h1
  rw [← h1, e, iteratedRightLieDeriv_const_mul]

end ArtinGaloisProofs.BlockRightDerivatives
