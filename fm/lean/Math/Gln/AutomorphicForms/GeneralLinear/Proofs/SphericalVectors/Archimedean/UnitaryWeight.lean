import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitaryGroupWeight
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cc_norm (t : 𝕜) : ‖cc t‖ = ‖t‖ := by
  have h1 : ‖t‖ = √(RCLike.re t * RCLike.re t + RCLike.im t * RCLike.im t) := by rw [← RCLike.normSq_apply, RCLike.sqrt_normSq_eq_norm]
  rw [h1, Complex.norm_eq_sqrt_sq_add_sq]
  simp [cc, sq]

theorem cc_one : cc (1 : 𝕜) = 1 := by simp [cc]
theorem cc_neg (x : 𝕜) : cc (-x) = -cc x := by simp [cc]; ring

theorem cc_cont : Continuous (cc : 𝕜 → ℂ) := by
  unfold cc
  exact (continuous_ofReal.comp RCLike.continuous_re).add ((continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)

theorem det_cont : Continuous fun o : GL (Fin n) 𝕜 => o.val.det := Units.continuous_val.matrix_det

theorem continuous_bK : Continuous (bK : GL (Fin n) 𝕜 → ℂ) := by
  unfold bK
  split_ifs
  · exact continuous_const.add (cc_cont.comp det_cont)
  · exact continuous_const

theorem conj_id (h : dd 𝕜 = 1) (x : 𝕜) : conj x = x := by
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : 𝕜) one_ne_zero).1 h x
  simp [Algebra.smul_def]

theorem det_mul_conj_det_of_unitary {o : GL (Fin n) 𝕜} (h : IsUnitaryGL o) : o.val.det * conj o.val.det = 1 := by
  have := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this

theorem det_norm {o : GL (Fin n) 𝕜} (h : IsUnitaryGL o) : ‖o.val.det‖ = 1 := by
  have h1 := congrArg norm (det_mul_conj_det_of_unitary h)
  rw [norm_mul, RCLike.norm_conj, norm_one] at h1
  nlinarith [norm_nonneg o.val.det]

theorem det_eq_one_or_neg_one_of_unitary (hd : dd 𝕜 = 1) {o : GL (Fin n) 𝕜} (h : IsUnitaryGL o) : o.val.det = 1 ∨ o.val.det = -1 := by
  have h1 := det_mul_conj_det_of_unitary h
  rw [conj_id hd] at h1
  exact mul_self_eq_one_iff.1 h1

theorem integrable_bK_of_NuK (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) : Integrable (bK : GL (Fin n) 𝕜 → ℂ) ν := by
  haveI := hν.1
  refine (integrable_const (2 : ℝ)).mono' continuous_bK.aestronglyMeasurable (hν.2.1.mono fun o ho => ?_)
  unfold bK
  split_ifs
  · calc ‖1 + cc o.val.det‖ ≤ ‖(1 : ℂ)‖ + ‖cc o.val.det‖ := norm_add_le _ _
      _ = 2 := by rw [cc_norm, det_norm ho]; norm_num
  · norm_num

theorem integral_bK_ne_zero (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) : ∫ o, bK o ∂ν ≠ 0 := by
  haveI := hν.1
  by_cases hd : dd 𝕜 = 1
  · by_cases hk : ∃ κ : GL (Fin n) 𝕜, IsUnitaryGL κ ∧ κ.val.det = -1
    · obtain ⟨κ, hκ, hdet⟩ := hk
      have h1 : ∫ o, bK (κ * o) ∂ν = ∫ o, bK o ∂ν := by
        conv_rhs => rw [← (hν.2.2 κ hκ).1]
        exact (integral_map (continuous_const_mul κ).measurable.aemeasurable continuous_bK.aestronglyMeasurable).symm
      have h2 : ∀ o : GL (Fin n) 𝕜, bK (κ * o) = 2 - bK o := fun o => by
        simp only [bK, if_pos hd, Units.val_mul, Matrix.det_mul, hdet, neg_mul, one_mul, cc_neg]; ring
      simp only [h2] at h1
      rw [integral_sub (integrable_const _) (integrable_bK_of_NuK ν hν)] at h1
      simp at h1
      intro h0
      rw [h0] at h1
      norm_num at h1
    · have h1 : ∫ o, bK o ∂ν = ∫ _, (2 : ℂ) ∂ν := integral_congr_ae (hν.2.1.mono fun o ho => by
        have : o.val.det = 1 := (det_eq_one_or_neg_one_of_unitary hd ho).resolve_right fun h => hk ⟨o, ho, h⟩
        simp only [bK, if_pos hd, this, cc_one]; norm_num)
      rw [h1]; simp
  · simp [bK, hd]

theorem main : JacquetFunctionals.St_k2 → CompactWeightProperties := by
  intro _ 𝕜 _ n ν hν
  refine ⟨continuous_bK, fun o ho => ⟨?_, fun hb hd => ?_⟩, fun κ o _ hκ => ?_, integral_bK_ne_zero ν hν⟩
  · unfold bK
    split_ifs
    · calc ‖1 + cc o.val.det‖ ≤ ‖(1 : ℂ)‖ + ‖cc o.val.det‖ := norm_add_le _ _
        _ = 2 := by rw [cc_norm, det_norm ho]; norm_num
    · norm_num
  · refine (det_eq_one_or_neg_one_of_unitary hd ho).resolve_right fun h => hb ?_
    simp [bK, hd, h, cc_neg, cc_one]
  · by_cases hd : dd 𝕜 = 1
    · simp [bK, hd, hκ hd]
    · simp [bK, hd]

end GeneralLinearForms.Proofs₂.UnitaryGroupWeight
