import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.ReproducingFunction
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5_l2cmp
variable {N : ℕ}

theorem mnorm_nonneg (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm A := by
  unfold ArtinGalois.KA.entrywiseNorm; positivity

theorem mnorm_mul_le (A B : Matrix (Fin N) (Fin N) ℂ) :
    ArtinGalois.KA.entrywiseNorm (A * B) ≤ ArtinGalois.KA.entrywiseNorm A * ArtinGalois.KA.entrywiseNorm B := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ∑ i, ∑ j, ‖(A * B) i j‖ ≤ ∑ i, ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans_eq (by simp [norm_mul])
    _ = ∑ i, ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ‖A i k‖ * ∑ k, ∑ j, ‖B k j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun k => ∑ j, ‖B k j‖) (fun _ _ => by positivity) (Finset.mem_univ k)
    _ = _ := by simp [Finset.sum_mul]

theorem mnorm_conj (A : Matrix (Fin N) (Fin N) ℂ) : ArtinGalois.KA.entrywiseNorm (A.map conj) = ArtinGalois.KA.entrywiseNorm A := by
  simp [ArtinGalois.KA.entrywiseNorm]

theorem continuous_mnorm : Continuous (ArtinGalois.KA.entrywiseNorm (N := N)) := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).norm

theorem continuousOn_bound : ContinuousOn
    (fun x : Matrix (Fin N) (Fin N) ℂ => ArtinGalois.KA.entrywiseNorm x * ArtinGalois.KA.entrywiseNorm x⁻¹) {x | IsUnit x.det} := by
  intro x hx
  have h : ContinuousAt (Inv.inv : Matrix (Fin N) (Fin N) ℂ → _) x := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (IsUnit.ne_zero hx)
  exact (continuous_mnorm.continuousAt.mul (continuous_mnorm.continuousAt.comp h)).continuousWithinAt

theorem translate (x s : Matrix (Fin N) (Fin N) ℂ) (hx : IsUnit x.det) :
    ArtinGalois.KA.entrywiseNorm s ≤ ArtinGalois.KA.entrywiseNorm x * ArtinGalois.KA.entrywiseNorm x⁻¹ * ArtinGalois.KA.entrywiseNorm (x⁻¹ * s * x.map conj) := by
  have hc : x.map conj * (x⁻¹).map conj = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hx]; simp
  have hs : x * (x⁻¹ * s * x.map conj) * (x⁻¹).map conj = s := by
    simp only [Matrix.mul_assoc, hc, Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_left _ _ hx]
  calc ArtinGalois.KA.entrywiseNorm s = ArtinGalois.KA.entrywiseNorm (x * (x⁻¹ * s * x.map conj) * (x⁻¹).map conj) := by rw [hs]
    _ ≤ ArtinGalois.KA.entrywiseNorm (x * (x⁻¹ * s * x.map conj)) * ArtinGalois.KA.entrywiseNorm ((x⁻¹).map conj) := mnorm_mul_le _ _
    _ ≤ ArtinGalois.KA.entrywiseNorm x * ArtinGalois.KA.entrywiseNorm (x⁻¹ * s * x.map conj) * ArtinGalois.KA.entrywiseNorm ((x⁻¹).map conj) :=
        mul_le_mul_of_nonneg_right (mnorm_mul_le _ _) (mnorm_nonneg _)
    _ = _ := by rw [mnorm_conj]; ring

end ArtinGaloisProofs.a5_l2cmp

open ArtinGaloisProofs.a5_l2cmp in
theorem ArtinGalois.EllipticWhittakerLocal.normComparison_holds : ArtinGalois.EllipticWhittakerLocal.L2Cmp := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2Cmp ArtinGalois.EllipticWhittakerLocal.L2CmpSt
  intro N K hK hsub
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuousOn_bound.mono hsub)
  refine ⟨(max B 1)⁻¹, by positivity, fun x hx s => ?_⟩
  have hb : ArtinGalois.KA.entrywiseNorm x * ArtinGalois.KA.entrywiseNorm x⁻¹ ≤ max B 1 :=
    (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (translate x s (hsub hx)).trans (mul_le_mul_of_nonneg_right hb (mnorm_nonneg _))
