import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.UnramifiedRepresentations
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.UnramifiedCriterion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedParameter
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF}

theorem exists_unif (y : LocalCorrespondence.LF) : ∃ ϖ : y.Kˣ, RamanujanSelberg.Unif y.v ϖ := by
  obtain ⟨a, ha⟩ := y.v.valuedAdicCompletion_surjective y.F (WithZero.exp (-1 : ℤ))
  have h0 : a ≠ 0 := by
    intro h; rw [h, map_zero] at ha; exact WithZero.exp_ne_zero ha.symm
  exact ⟨Units.mk0 a h0, ha⟩

theorem one_lt_q (y : LocalCorrespondence.LF) : 1 < y.q := by
  rw [LocalCorrespondence.LF.q, Nat.one_lt_iff_ne_zero_and_ne_one]
  exact ⟨fun h => y.v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h),
    fun h => y.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)⟩

theorem norm_unif {x : LocalCorrespondence.LF} {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := by
  rw [NumberField.FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

theorem unr_val {x : LocalCorrespondence.LF} (c : x.Kˣ →* ℂˣ) (u : ℂ) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ)
    (hc1 : ∀ z : x.Kˣ, ‖(z : x.K)‖ = 1 → c z = 1) (hcϖ : ((c ϖ : ℂˣ) : ℂ) = u)
    (z : x.Kˣ) (d : ℤ) (hz : ‖(z : x.K)‖ = (x.q : ℝ) ^ d) : ((c z : ℂˣ) : ℂ) = u ^ (-d) := by
  have hq : (0 : ℝ) < x.q := Nat.cast_pos.mpr (by have := one_lt_q x; omega)
  have h1 : ‖((z * ϖ ^ d : x.Kˣ) : x.K)‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif hϖ, hz, _root_.inv_zpow',
      ← zpow_add₀ hq.ne', add_neg_cancel, zpow_zero]
  have h2 := hc1 _ h1
  rw [map_mul, map_zpow] at h2
  have h3 : c z = (c ϖ ^ d)⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [h3, ← _root_.zpow_neg, Units.val_zpow_eq_zpow_val, hcϖ]

theorem one_eq (M : Mat 1) : M = M.det • (1 : Mat 1) := by
  ext i j; fin_cases i; fin_cases j; simp

theorem nil_one (M : Mat 1) (h : IsNilpotent M) : M = 0 := by
  obtain ⟨k, hk⟩ := h
  have h1 := congrArg Matrix.det hk
  rw [det_pow, det_zero] at h1
  have h2 : M.det = 0 := pow_eq_zero_iff'.mp h1 |>.1
  rw [one_eq M, h2, zero_smul]

theorem ess_zero_of_norm_det_eq_one (V : WD x 1) (h : ∀ w, ‖(V.ρ w).det‖ = 1) : V.IsEssentiallyDiscreteParameter 0 := by
  refine ⟨⟨1, 0, V, ⟨Nat.one_pos, fun S _ => ?_⟩, ⟨by norm_num, 1, ?_, fun w => ?_⟩⟩, fun w => ?_⟩
  · have : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.mpr (by simp)
    exact IsSimpleOrder.eq_bot_or_eq_top S
  · refine eq_top_iff.2 (le_iSup_of_le 0 ?_)
    simp
  · simp [nrm]
  · simpa [nrm, det_fin_one] using h w

theorem zero_of {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ)
    (hj : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (M : Mat n) (hM : ∀ i, M * j i = 0) : M = 0 := by
  have h : LinearMap.range (⊤ : Submodule ℂ (Fin n → ℂ)).subtype ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.range_subtype, ← hj]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    simp [mulVec_mulVec, hM i]
  rw [Submodule.range_subtype, top_le_iff, LinearMap.ker_eq_top] at h
  exact (Matrix.toLin'.map_eq_zero_iff).1 h

end ArtinGaloisProofs.UnramifiedParameter
