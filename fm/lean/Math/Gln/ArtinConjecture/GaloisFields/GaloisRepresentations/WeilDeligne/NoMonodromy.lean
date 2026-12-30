import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.EigenbasisIntertwiner
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.locFin
open ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem key {m : ℕ} {V X : WD x m} (hsV : ArtinGalois.Par.SmallF V) (hN : V.N = 0) {Φ : x.W} (hΦ : deg Φ = -1)
    {M : LocalCorrespondence.Mat m} (hMu : IsUnit M) (hM : ∀ w, X.ρ w * M = M * V.ρ w)
    {c : ℂ} {u v : Fin m → ℂ} (hu0 : u ≠ 0) (hu : V.ρ Φ *ᵥ u = c • u) (hv : X.ρ Φ *ᵥ v = c • v) :
    X.N *ᵥ v = 0 := by
  by_contra hy
  have hy1 : X.ρ Φ *ᵥ (X.N *ᵥ v) = (nrm 1 Φ * c) • (X.N *ᵥ v) := by
    have e := congrArg (· *ᵥ v) (X.rel Φ)
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv, Matrix.mulVec_smul, smul_smul] at e
    exact e
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hMu
  have hz : M *ᵥ (M⁻¹ *ᵥ (X.N *ᵥ v)) = X.N *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  set z := M⁻¹ *ᵥ (X.N *ᵥ v) with hzdef
  have hz0 : z ≠ 0 := by
    intro h
    apply hy
    rw [← hz, h, Matrix.mulVec_zero]
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hMu
  have hz1 : V.ρ Φ *ᵥ z = (nrm 1 Φ * c) • z := by
    apply hinj
    rw [Matrix.mulVec_mulVec, ← hM, ← Matrix.mulVec_mulVec, hz, hy1, Matrix.mulVec_smul, hz]
  obtain ⟨a, ha0, ha1⟩ : ∃ a : Fin m → ℂ, a ≠ 0 ∧ (V.ρ Φ)ᵀ *ᵥ a = (nrm 1 Φ * c) • a := by
    have hd0 : (V.ρ Φ - (nrm 1 Φ * c) • (1 : LocalCorrespondence.Mat m)).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.1
      exact ⟨z, hz0, by rw [Matrix.sub_mulVec, hz1, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]⟩
    have hd1 : ((V.ρ Φ)ᵀ - (nrm 1 Φ * c) • (1 : LocalCorrespondence.Mat m)).det = 0 := by
      rw [← hd0, ← Matrix.det_transpose (V.ρ Φ - (nrm 1 Φ * c) • (1 : LocalCorrespondence.Mat m))]
      congr 1
      simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd1
    refine ⟨a, ha0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at ha
    exact ha
  have u1 := (small_bounds hsV Φ hΦ c u hu0).1 (by rw [hN, Matrix.zero_mulVec]) hu
  have u2 := (small_bounds hsV Φ hΦ _ a ha0).2 (by rw [hN, Matrix.transpose_zero, Matrix.zero_mulVec]) ha1
  rw [norm_mul, norm_nrm, hΦ] at u2
  have hq := qR_one_lt x
  have hQ0 : (0 : ℝ) < x.q := by linarith
  simp only [Int.cast_neg, Int.cast_one, Complex.one_re, mul_one] at u2
  have h3 : (x.q : ℝ) ^ (-1 : ℝ) * ‖c‖ < (x.q : ℝ) ^ (-1 / 2 : ℝ) := by
    calc (x.q : ℝ) ^ (-1 : ℝ) * ‖c‖ < (x.q : ℝ) ^ (-1 : ℝ) * (x.q : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left u1 (Real.rpow_pos_of_pos hQ0 _)
      _ = (x.q : ℝ) ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hQ0]; norm_num
  linarith

theorem main (x : LocalCorrespondence.LF) (hΦ : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1) (m : ℕ) (χ : Fin m → WD x 1) (V X : WD x m)
    (hV : WD.IsSum χ 0 V) (hsV : ArtinGalois.Par.SmallF V)
    (hm : ∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1} → ArtinGalois.Par.mult V μ = ArtinGalois.Par.mult X μ) : V.Iso X := by
  obtain ⟨Φ, hΦ⟩ := hΦ
  obtain ⟨j, hsp, hj⟩ := sum_rng hV
  have hN : V.N = 0 := N_zero_of j hsp fun i => (hj i).1
  have hr : ∀ i, LinearMap.range (j i).mulVecLin ≤ eig V (chr (χ i)) := fun i => (hj i).2
  have hint : DirectSum.IsInternal (eig V) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (eig_indep V) (eig_top j hsp hr)
  have hle : ∀ ν, Module.finrank ℂ (eig V ν) ≤ Module.finrank ℂ (eig X ν) := by
    intro ν
    by_cases h0 : eig V ν = ⊥
    · rw [h0]
      simp
    · obtain ⟨i, rfl⟩ := eig_ne_bot j hsp hr ν h0
      exact (hm _ (chr_open _)).le
  obtain ⟨ι, bV, lab, bX, hbV, hbX, hli⟩ := exists_bases V X hint hle
  obtain ⟨M, hMu, hMb, hM⟩ := mk_M V X bV lab bX hbV hbX hli
  have hXN : X.N * M = 0 := mat_ext_b bV fun k => by
    rw [← Matrix.mulVec_mulVec, hMb, Matrix.zero_mulVec]
    exact key hsV hN hΦ hMu hM (bV.ne_zero k) (mem_eig.1 (hbV k) Φ) (mem_eig.1 (hbX k) Φ)
  exact ⟨hMu.unit, by rw [IsUnit.unit_spec, hXN, hN, Matrix.mul_zero], fun w => by
    rw [IsUnit.unit_spec]; exact hM w⟩

end ArtinGaloisProofs.locFin
