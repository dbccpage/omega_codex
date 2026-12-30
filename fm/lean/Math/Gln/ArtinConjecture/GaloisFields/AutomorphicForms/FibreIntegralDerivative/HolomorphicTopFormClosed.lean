import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SegmentHomotopy
import Gln.ArtinConjecture.GaloisFields.Analysis.AlternatingSums.LeibnizRule
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative

section A
variable {J : Type} [Fintype J] [DecidableEq J]

def detAlternating : (J → ℂ) [⋀^Fin (Fintype.card J)]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating (n := Fin (Fintype.card J)) (R := ℂ)).compLinearMap
    (LinearMap.funLeft ℂ ℂ (Fintype.equivFin J).symm)

theorem detAlternating_apply (w : Fin (Fintype.card J) → J → ℂ) :
    detAlternating w = (Matrix.of fun r c => w r ((Fintype.equivFin J).symm c)).det := rfl

def detContinuousAlternating : (J → ℂ) [⋀^Fin (Fintype.card J)]→L[ℝ] ℂ where
  toContinuousMultilinearMap :=
    ⟨(detAlternating (J := J)).toMultilinearMap.restrictScalars ℝ, by
      change Continuous fun w : Fin (Fintype.card J) → J → ℂ =>
        (Matrix.of fun r c => w r ((Fintype.equivFin J).symm c)).det
      exact Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => by
        simp only [Matrix.of_apply]
        exact (continuous_apply ((Fintype.equivFin J).symm c)).comp (continuous_apply r))⟩
  map_eq_zero_of_eq' v i j h hij := (detAlternating (J := J)).map_eq_zero_of_eq v h hij

theorem detContinuousAlternating_apply (w : Fin (Fintype.card J) → J → ℂ) :
    detContinuousAlternating w = (Matrix.of fun r c => w r ((Fintype.equivFin J).symm c)).det := rfl

theorem laplace0 (v : Fin (Fintype.card J + 1) → J → ℂ) (l : J) :
    ∑ k : Fin (Fintype.card J + 1), (-1 : ℂ) ^ (k : ℕ) * (v k l * detContinuousAlternating (Fin.removeNth k v)) = 0 := by
  set e := Fintype.equivFin J
  let M : Matrix (Fin (Fintype.card J + 1)) (Fin (Fintype.card J + 1)) ℂ :=
    Matrix.of fun k c => Fin.cases (v k l) (fun c' => v k (e.symm c')) c
  have h0 : M.det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := 0) (j := (e l).succ) (Fin.succ_ne_zero _).symm fun k => ?_
    simp [M]
  rw [Matrix.det_succ_column_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [detContinuousAlternating_apply]
  simp only [M, Matrix.of_apply, Fin.cases_zero, mul_assoc]
  congr 2

theorem continuousLinearMap_apply_eq_sum (L : (J → ℂ) →L[ℂ] ℂ) (w : J → ℂ) :
    L w = ∑ l, w l * L (fun j => if l = j then 1 else 0) := by
  conv_lhs => rw [pi_eq_sum_univ w]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem extDeriv_holo (Ψ : (J → ℂ) → ℂ) (ζ : J → ℂ) (hΨ : DifferentiableAt ℂ Ψ ζ) :
    extDeriv (fun ζ => Ψ ζ • (detContinuousAlternating : (J → ℂ) [⋀^Fin (Fintype.card J)]→L[ℝ] ℂ)) ζ = 0 := by
  have hR : DifferentiableAt ℝ Ψ ζ := hΨ.restrictScalars ℝ
  ext v
  rw [extDeriv_apply (hR.smul_const _)]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  simp only [fderiv_mul_const hR, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hΨ.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars']
  have key : ∀ k : Fin (Fintype.card J + 1), detContinuousAlternating (Fin.removeNth k v) * fderiv ℂ Ψ ζ (v k) =
      ∑ l, fderiv ℂ Ψ ζ (fun j => if l = j then 1 else 0) * (v k l * detContinuousAlternating (Fin.removeNth k v)) := by
    intro k
    rw [continuousLinearMap_apply_eq_sum (fderiv ℂ Ψ ζ) (v k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [key, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have := laplace0 v l
  calc ∑ k : Fin (Fintype.card J + 1), (-1 : ℤ) ^ (k : ℕ) •
        (fderiv ℂ Ψ ζ (fun j => if l = j then 1 else 0) * (v k l * detContinuousAlternating (Fin.removeNth k v)))
      = fderiv ℂ Ψ ζ (fun j => if l = j then 1 else 0) * ∑ k : Fin (Fintype.card J + 1), (-1 : ℂ) ^ (k : ℕ) *
          (v k l * detContinuousAlternating (Fin.removeNth k v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [zsmul_eq_mul]; push_cast; ring
    _ = 0 := by rw [this, mul_zero]

end A
end ArtinGaloisProofs.FiberIntegralDerivative
