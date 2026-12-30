import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.Hilbert90
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section

namespace ArtinGaloisProofs.ArchimedeanLieRegularity
open ArtinGaloisProofs.ThetaRegularity
variable {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem map_star_mul (b B : Matrix (Fin N) (Fin N) ℂ) : (b * B).map star = b.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply, Matrix.map_apply, star_sum]

theorem contDiffOn_comp_inv_mul_mul_map_star (Φ v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {a | IsUnit a.det})
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsProbabilityMeasure μ]
    (hΦ : ∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det →
      Φ (a⁻¹ * a.map star) = ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a) ∂μ)
    (S : Matrix (Fin N) (Fin N) ℂ) (hS : S * S.map star = 1) :
    ContDiffOn ℝ ∞ (fun B => Φ (B⁻¹ * S * B.map star)) (invertibleMatrices₂ N) := by
  haveI := orthogonalGroup_compactSpace (N := N)
  obtain ⟨b, hb, hbS⟩ := h90 S hS
  let oC : Matrix.orthogonalGroup (Fin N) ℝ → Matrix (Fin N) (Fin N) ℂ := fun o =>
    (o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)
  have hoC : Continuous oC := continuous_subtype_val.matrix_map Complex.continuous_ofReal
  have hoU : ∀ o, IsUnit (oC o).det := fun o => by
    have h1 : (o : Matrix (Fin N) (Fin N) ℝ) * (o : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 o.2
    have h2 : (oC o).det = algebraMap ℝ ℂ (o : Matrix (Fin N) (Fin N) ℝ).det :=
      ((algebraMap ℝ ℂ).map_det _).symm
    rw [h2]
    refine isUnit_iff_ne_zero.2 ?_
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let L : Matrix.orthogonalGroup (Fin N) ℝ → Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ := fun o =>
    LinearMap.toContinuousLinearMap
      { toFun := fun B => oC o * (b * B)
        map_add' := fun B B' => by simp [Matrix.mul_add]
        map_smul' := fun r B => by simp [Matrix.mul_smul] }
  have hL : Continuous L := continuous_clm_apply.2 fun B => by
    show Continuous fun o => oC o * (b * B)
    exact hoC.matrix_mul continuous_const
  have hUV : ∀ o, ∀ B ∈ invertibleMatrices₂ N, L o B ∈ invertibleMatrices₂ N := fun o B hB => by
    show IsUnit (oC o * (b * B)).det
    rw [det_mul, det_mul]; exact (hoU o).mul (hb.mul hB)
  have hsm : ContDiffOn ℝ ∞ (fun B => ∫ o, v (L o B) * 1 ∂μ) (invertibleMatrices₂ N) :=
    contDiffOn_infty.2 fun m => contDiffOn_parametric_integral μ hL isOpen_invertibleMatrices isOpen_invertibleMatrices hUV m hv continuous_const
  refine hsm.congr fun B hB => ?_
  simp only [mul_one]
  have hbB : IsUnit (b * B).det := by rw [det_mul]; exact hb.mul hB
  have e : B⁻¹ * S * B.map star = (b * B)⁻¹ * (b * B).map star := by
    rw [Matrix.mul_inv_rev, map_star_mul, ← hbS]
    have : b⁻¹ * (b * S * B.map star) = S * B.map star := by
      rw [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hb]
    rw [mul_assoc B⁻¹ b⁻¹, this, mul_assoc]
  rw [e, hΦ _ hbB]
  rfl

theorem mnorm_nonneg (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ArtinGalois.KA.entrywiseNorm M := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem place_bound (Φ v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {a | IsUnit a.det})
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsProbabilityMeasure μ]
    (hΦ : ∀ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det →
      Φ (a⁻¹ * a.map star) = ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a) ∂μ)
    (κ : ℕ) (hbd : ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map star = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map star)) 0‖ ≤
        C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)))
    (l : List (Matrix (Fin N) (Fin N) ℂ)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Matrix (Fin N) (Fin N) ℂ,
      S * S.map star = 1 →
      ContDiffOn ℝ ∞ (iteratedRightLieDeriv l (fun B => Φ (B⁻¹ * S * B.map star))) (invertibleMatrices₂ N) ∧
      ‖iteratedRightLieDeriv l (fun B => Φ (B⁻¹ * S * B.map star)) 1‖ ≤ K * ArtinGalois.KA.entrywiseNorm S ^ (-(κ : ℝ)) := by
  choose C hC using hbd
  obtain ⟨K0, hK0, hK⟩ := derBound (N := N) l
  refine ⟨K0 * ∑ i ∈ Finset.range (l.length + 1), max (C i) 0,
    mul_nonneg hK0 (Finset.sum_nonneg fun _ _ => le_max_right _ _), fun S hS => ?_⟩
  have hG := contDiffOn_comp_inv_mul_mul_map_star Φ v hv μ hΦ S hS
  refine ⟨contDiffOn_iteratedRightLieDeriv _ hG l, ?_⟩
  have hm : 0 ≤ ArtinGalois.KA.entrywiseNorm S ^ (-(κ : ℝ)) := Real.rpow_nonneg (mnorm_nonneg S) _
  refine le_trans (hK _ hG) ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact le_trans (hC i S hS) (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
end ArtinGaloisProofs.ArchimedeanLieRegularity
