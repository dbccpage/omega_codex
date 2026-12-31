import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section

namespace ArtinGaloisProofs.ThetaRegularity
variable {N : ℕ}
def rightLieDeriv (X : Matrix (Fin N) (Fin N) ℂ) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) (B : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  deriv (fun t : ℝ => f (B * NormedSpace.exp ((t : ℂ) • X))) 0
def iteratedRightLieDeriv (l : List (Matrix (Fin N) (Fin N) ℂ)) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) : Matrix (Fin N) (Fin N) ℂ → ℂ :=
  l.foldr rightLieDeriv f
def oneParameterWordProd : (l : List (Matrix (Fin N) (Fin N) ℂ)) → (Fin l.length → ℝ) → Matrix (Fin N) (Fin N) ℂ
  | [], _ => 1
  | X :: l, t => NormedSpace.exp ((t 0 : ℂ) • X) * oneParameterWordProd l (Fin.tail t)
def invertibleMatrices₂ (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) := {B | IsUnit B.det}
end ArtinGaloisProofs.ThetaRegularity

namespace ArtinGaloisProofs.ArchimedeanLieRegularity
open ArtinGaloisProofs.ThetaRegularity
variable {N : ℕ}

section infiniteLFactorInv_eq_gammaFactor_inv
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem contDiff_exp_smul_apply (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ContDiff ℝ ∞ (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) i j) := by
  have e : ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) :=
    e.comp (Complex.ofRealCLM.contDiff.smul contDiff_const)
  let ent : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap ent).contDiff.comp h1
theorem exp_ent_deriv (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) i j) (X i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) (NormedSpace.exp ((0 : ℝ) • X) * X) 0 :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  let ent : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h2 := (LinearMap.toContinuousLinearMap ent).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) i j) (X i j) 0 := h2
  have e : ∀ t : ℝ, (t : ℂ) • X = t • X := fun t => by
    ext a b; simp [Matrix.smul_apply, Complex.real_smul]
  simp only [e]; exact h3
end infiniteLFactorInv_eq_gammaFactor_inv

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem contDiff_matrix_iff_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f : E → Matrix (Fin N) (Fin N) ℂ} : ContDiff ℝ n f ↔ ∀ i j, ContDiff ℝ n fun x => f x i j :=
  ⟨fun h i j => contDiff_pi.1 (contDiff_pi.1 h i) j, fun h => contDiff_pi.2 fun i => contDiff_pi.2 fun j => h i j⟩
theorem contDiff_matrix_mul₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f g : E → Matrix (Fin N) (Fin N) ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun x => f x * g x :=
  contDiff_matrix_iff_entries.2 fun i j => by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (contDiff_matrix_iff_entries.1 hf i k).mul (contDiff_matrix_iff_entries.1 hg k j)
theorem contDiff_exp_smul_matrix (X : Matrix (Fin N) (Fin N) ℂ) : ContDiff ℝ ∞ (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) :=
  contDiff_matrix_iff_entries.2 fun i j => contDiff_exp_smul_apply X i j
theorem path_deriv (B X : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℝ => B * NormedSpace.exp ((t : ℂ) • X)) (B * X) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (exp_ent_deriv X k j).const_mul (B i k)

theorem isOpen_invertibleMatrices : IsOpen (invertibleMatrices₂ N) := Units.isOpen.preimage (continuous_id.matrix_det)
theorem exp_unit (M : Matrix (Fin N) (Fin N) ℂ) : IsUnit (NormedSpace.exp M).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp M)
theorem mul_exp_mem {B : Matrix (Fin N) (Fin N) ℂ} (hB : B ∈ invertibleMatrices₂ N) (M : Matrix (Fin N) (Fin N) ℂ) :
    B * NormedSpace.exp M ∈ invertibleMatrices₂ N := by
  show IsUnit (B * _).det
  rw [Matrix.det_mul]; exact hB.mul (exp_unit M)
theorem exp_zero' (X : Matrix (Fin N) (Fin N) ℂ) : NormedSpace.exp (((0 : ℝ) : ℂ) • X) = 1 := by
  simp

theorem rightLieDeriv_eq {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {B : Matrix (Fin N) (Fin N) ℂ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hf : DifferentiableAt ℝ f B) : rightLieDeriv X f B = fderiv ℝ f B (B * X) := by
  have h := path_deriv B X
  have h0 : B * NormedSpace.exp (((0 : ℝ) : ℂ) • X) = B := by rw [exp_zero', mul_one]
  rw [← h0] at hf
  have := hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  rw [h0] at this
  exact this.deriv

theorem contDiffOn_iteratedRightLieDeriv (f : Matrix (Fin N) (Fin N) ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f (invertibleMatrices₂ N)) :
    ∀ l : List (Matrix (Fin N) (Fin N) ℂ), ContDiffOn ℝ ∞ (iteratedRightLieDeriv l f) (invertibleMatrices₂ N) := by
  intro l
  induction l with
  | nil => exact hf
  | cons X l ih =>
    have h1 : ContDiffOn ℝ ∞ (fun B => fderiv ℝ (iteratedRightLieDeriv l f) B (B * X)) (invertibleMatrices₂ N) :=
      (ih.fderiv_of_isOpen isOpen_invertibleMatrices (by simp)).clm_apply
        (contDiff_matrix_mul₂ contDiff_id contDiff_const).contDiffOn
    refine h1.congr fun B hB => ?_
    exact rightLieDeriv_eq X ((ih.differentiableOn (by simp)).differentiableAt (isOpen_invertibleMatrices.mem_nhds hB))

theorem oneParameterWordProd_zero (l : List (Matrix (Fin N) (Fin N) ℂ)) : oneParameterWordProd l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    have : Fin.tail (0 : Fin (l.length + 1) → ℝ) = 0 := rfl
    show NormedSpace.exp ((((0 : Fin (l.length + 1) → ℝ) 0 : ℝ) : ℂ) • X) *
      oneParameterWordProd l (Fin.tail (0 : Fin (l.length + 1) → ℝ)) = 1
    rw [this, ih, Pi.zero_apply, exp_zero', one_mul]

theorem contDiff_oneParameterWordProd (l : List (Matrix (Fin N) (Fin N) ℂ)) : ContDiff ℝ ∞ (oneParameterWordProd l) := by
  induction l with
  | nil => exact contDiff_const
  | cons X l ih =>
    have ht : ContDiff ℝ ∞ (fun t : Fin (l.length + 1) → ℝ => Fin.tail t) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
    exact contDiff_matrix_mul₂ ((contDiff_exp_smul_matrix X).comp (contDiff_apply ℝ ℝ 0)) (ih.comp ht)

theorem oneParameterWordProd_mem (l : List (Matrix (Fin N) (Fin N) ℂ)) (t : Fin l.length → ℝ) : oneParameterWordProd l t ∈ invertibleMatrices₂ N := by
  induction l with
  | nil => show IsUnit (1 : Matrix (Fin N) (Fin N) ℂ).det; simp
  | cons X l ih =>
    show IsUnit (NormedSpace.exp (((t 0 : ℝ) : ℂ) • X) * oneParameterWordProd l (Fin.tail t)).det
    rw [Matrix.det_mul]; exact (exp_unit _).mul (ih _)
end ArtinGaloisProofs.ArchimedeanLieRegularity
