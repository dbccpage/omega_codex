import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
set_option autoImplicit false
open Matrix Filter Topology MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.ka3

variable {N : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

instance borelSpace_realOrthogonalGroup₂ : BorelSpace (Matrix.orthogonalGroup (Fin N) ℝ) := ⟨rfl⟩

theorem integral_right (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [μ.IsMulRightInvariant]
    (f : Matrix.orthogonalGroup (Fin N) ℝ → ℂ) (k : Matrix.orthogonalGroup (Fin N) ℝ) :
    ∫ o, f (o * k) ∂μ = ∫ o, f o ∂μ := integral_mul_right_eq_self f k

theorem exp_mul_exp_neg {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin N) (Fin N) 𝕜) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

theorem map_real_exp (B : Matrix (Fin N) (Fin N) ℝ) :
    (NormedSpace.exp B).map (algebraMap ℝ ℂ) = NormedSpace.exp (B.map (algebraMap ℝ ℂ)) :=
  NormedSpace.map_exp ((algebraMap ℝ ℂ).mapMatrix)
    (show Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A.map (algebraMap ℝ ℂ)) from
      continuous_id.matrix_map Complex.continuous_ofReal) B

theorem map_conj_exp (A : Matrix (Fin N) (Fin N) ℂ) :
    (NormedSpace.exp A).map (starRingEnd ℂ) = NormedSpace.exp (A.map (starRingEnd ℂ)) :=
  NormedSpace.map_exp ((starRingEnd ℂ).mapMatrix)
    (show Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.map (starRingEnd ℂ)) from
      continuous_id.matrix_map Complex.continuous_conj) A

theorem exp_entry_diff (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    Differentiable ℂ (fun t : ℂ => (NormedSpace.exp (t • X)) i j) := by
  intro t
  have h1 : DifferentiableAt ℂ (fun t : ℂ => NormedSpace.exp (t • X)) t :=
    (hasDerivAt_exp_smul_const X t).differentiableAt
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiableAt.comp t h1

theorem orth_exp (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Yᵀ = -Y) (t : ℝ) :
    NormedSpace.exp (t • Y) ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, transpose_smul, hY, smul_neg, exp_mul_exp_neg]

theorem entry_le_one {𝕜 : Type*} [RCLike 𝕜] (u : Matrix (Fin N) (Fin N) 𝕜)
    (hu : u ∈ Matrix.unitaryGroup (Fin N) 𝕜) (i j : Fin N) : ‖u i j‖ ≤ 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hu) i) i
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have h2 : ∑ k, ((‖u i k‖ ^ 2 : ℝ) : 𝕜) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl (fun k _ => ?_); rw [RCLike.star_def, RCLike.mul_conj]; push_cast; ring
  rw [← RCLike.ofReal_sum, ← RCLike.ofReal_one, RCLike.ofReal_inj] at h2
  have h3 : ‖u i j‖ ^ 2 ≤ 1 := by
    rw [← h2]; exact Finset.single_le_sum (f := fun k => ‖u i k‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  nlinarith [norm_nonneg (u i j)]

theorem entry_mul_le (A B : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin N) : ‖(A * B) i j‖ ≤ N * (a * b) := by
  rw [mul_apply]
  calc ‖∑ k, A i k * B k j‖ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin N, a * b := Finset.sum_le_sum (fun k _ => by
        rw [norm_mul]; exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _)
          ((norm_nonneg _).trans (hA i k)))
    _ = N * (a * b) := by simp

theorem mnorm_le (A : Matrix (Fin N) (Fin N) ℂ) (a : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ a) :
    ArtinGalois.KA.entrywiseNorm A ≤ N * (N * a) := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin N, ∑ _j : Fin N, a :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hA i j))
    _ = _ := by simp

theorem det_bound {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (B : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ B) : ‖A.det‖ ≤ (Fintype.card n).factorial * B ^ (Fintype.card n) := by
  have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := A) (x := B) hA
  simp only [nsmul_eq_mul] at this
  exact this

theorem zpow_factor_le (x : ℂ) (e : ℤ) (K : ℝ) (hK : 1 ≤ K) (hx : ‖x‖ ≤ K)
    (h : 0 ≤ e ∨ K⁻¹ ≤ ‖x‖) : ‖x ^ e‖ ≤ K ^ e.natAbs := by
  rw [norm_zpow]
  rcases h with h | h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [zpow_natCast, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) hx m
  · have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (inv_pos.2 (by linarith)) h
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      simp only [zpow_natCast, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) hx m
    · have : e = -(e.natAbs : ℤ) := by omega
      rw [this, _root_.zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg x)) (by
        calc ‖x‖⁻¹ ≤ (K⁻¹)⁻¹ := inv_anti₀ (by positivity) h
          _ = K := inv_inv K) _

end ArtinGaloisProofs.ka3
