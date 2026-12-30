import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LowerLeftMinor
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N r : ℕ}

def bz (X : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun i j => if h : i.val < r ∧ j.val < r then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem blk_mem (hr : r ≤ N) {A : Matrix (Fin r) (Fin r) ℂ} (hA : A ∈ invertibleMatrices₂ r) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ invertibleMatrices₂ N) : (ArtinGaloisProofs.SliceMinorEstimates.blk A : Matrix (Fin N) (Fin N) ℂ) * U ∈ invertibleMatrices₂ N := by
  show IsUnit (_ * U).det
  rw [Matrix.det_mul]
  refine IsUnit.mul ?_ hU
  exact (Matrix.isUnit_iff_isUnit_det _).1 (ArtinGaloisProofs.SliceMinorEstimates.isUnit_blk hr A ((Matrix.isUnit_iff_isUnit_det _).2 hA))

theorem contDiff_block : ContDiff ℝ ∞ (fun A : Matrix (Fin r) (Fin r) ℂ => (ArtinGaloisProofs.SliceMinorEstimates.blk A : Matrix (Fin N) (Fin N) ℂ)) := by
  refine contDiff_matrix_iff_entries.2 fun i j => ?_
  simp only [ArtinGaloisProofs.SliceMinorEstimates.blk, Matrix.of_apply]
  split_ifs with h
  · exact (contDiff_apply ℝ ℂ (⟨j, h.2⟩ : Fin r)).comp (contDiff_apply ℝ (Fin r → ℂ) (⟨i, h.1⟩ : Fin r))
  · exact contDiff_const
  · exact contDiff_const

theorem blk_exp_deriv (X : Matrix (Fin r) (Fin r) ℂ) :
    HasDerivAt (fun t : ℝ => (ArtinGaloisProofs.SliceMinorEstimates.blk (NormedSpace.exp ((t : ℂ) • X)) : Matrix (Fin N) (Fin N) ℂ))
      (bz X) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [ArtinGaloisProofs.SliceMinorEstimates.blk, bz, Matrix.of_apply]
  split_ifs with h h'
  · exact exp_ent_deriv X _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

theorem lmul_deriv {f : ℝ → Matrix (Fin N) (Fin N) ℂ} {f' : Matrix (Fin N) (Fin N) ℂ} (C D : Matrix (Fin N) (Fin N) ℂ)
    (h : HasDerivAt f f' 0) : HasDerivAt (fun t => C * f t * D) (C * f' * D) 0 := by
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun M => C * M * D
      map_add' := fun x y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by simp }
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

theorem chain (hr : r ≤ N) (U : Matrix (Fin N) (Fin N) ℂ) (hU : U ∈ invertibleMatrices₂ N)
    (hUc : ∀ X : Matrix (Fin r) (Fin r) ℂ, U * bz X = bz X)
    (E : Matrix (Fin N) (Fin N) ℂ → ℂ) (hE : ContDiffOn ℝ ∞ E (invertibleMatrices₂ N)) :
    ∀ (l : List (Matrix (Fin r) (Fin r) ℂ)) (A : Matrix (Fin r) (Fin r) ℂ), A ∈ invertibleMatrices₂ r →
      iteratedRightLieDeriv l (fun A => E (ArtinGaloisProofs.SliceMinorEstimates.blk A * U)) A =
        iteratedRightLieDeriv (l.map fun X => bz X * U) E (ArtinGaloisProofs.SliceMinorEstimates.blk A * U) := by
  intro l
  induction l with
  | nil => intro A _; rfl
  | cons X l ih =>
    intro A hA
    show rightLieDeriv X (iteratedRightLieDeriv l fun A => E (ArtinGaloisProofs.SliceMinorEstimates.blk A * U)) A =
      rightLieDeriv (bz X * U) (iteratedRightLieDeriv (l.map fun X => bz X * U) E) (ArtinGaloisProofs.SliceMinorEstimates.blk A * U)
    have hD : ContDiffOn ℝ ∞ (iteratedRightLieDeriv (l.map fun X => bz X * U) E) (invertibleMatrices₂ N) := contDiffOn_iteratedRightLieDeriv E hE _
    have hB := blk_mem hr hA hU
    have hdiff : DifferentiableAt ℝ (iteratedRightLieDeriv (l.map fun X => bz X * U) E) (ArtinGaloisProofs.SliceMinorEstimates.blk A * U) :=
      (hD.differentiableOn (by simp)).differentiableAt (isOpen_invertibleMatrices.mem_nhds hB)
    rw [rightLieDeriv_eq _ hdiff]
    unfold rightLieDeriv
    have e : (fun t : ℝ => iteratedRightLieDeriv l (fun A => E (ArtinGaloisProofs.SliceMinorEstimates.blk A * U)) (A * NormedSpace.exp ((t : ℂ) • X))) =
        fun t : ℝ => iteratedRightLieDeriv (l.map fun X => bz X * U) E
          (ArtinGaloisProofs.SliceMinorEstimates.blk A * ArtinGaloisProofs.SliceMinorEstimates.blk (NormedSpace.exp ((t : ℂ) • X)) * U) := by
      funext t
      rw [ih _ (mul_exp_mem hA _), ArtinGaloisProofs.SliceMinorEstimates.blk_mul hr]
    rw [e]
    have hp := lmul_deriv (ArtinGaloisProofs.SliceMinorEstimates.blk A) U (blk_exp_deriv (N := N) X)
    have h0 : ArtinGaloisProofs.SliceMinorEstimates.blk A * ArtinGaloisProofs.SliceMinorEstimates.blk (NormedSpace.exp (((0 : ℝ) : ℂ) • X)) * U =
        ArtinGaloisProofs.SliceMinorEstimates.blk A * U := by
      rw [exp_zero', ArtinGaloisProofs.SliceMinorEstimates.blk_one, Matrix.mul_one]
    rw [← h0] at hdiff
    have := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
    have h2 : deriv (fun t : ℝ => iteratedRightLieDeriv (l.map fun X => bz X * U) E
        (ArtinGaloisProofs.SliceMinorEstimates.blk A * ArtinGaloisProofs.SliceMinorEstimates.blk (NormedSpace.exp ((t : ℂ) • X)) * U)) 0 =
        fderiv ℝ (iteratedRightLieDeriv (l.map fun X => bz X * U) E)
          (ArtinGaloisProofs.SliceMinorEstimates.blk A * ArtinGaloisProofs.SliceMinorEstimates.blk (NormedSpace.exp (((0 : ℝ) : ℂ) • X)) * U)
          (ArtinGaloisProofs.SliceMinorEstimates.blk A * bz X * U) := this.deriv
    rw [h2, h0]
    congr 1
    rw [Matrix.mul_assoc (ArtinGaloisProofs.SliceMinorEstimates.blk A) U, ← Matrix.mul_assoc U, hUc, Matrix.mul_assoc]

end ArtinGaloisProofs.BlockRightDerivatives
