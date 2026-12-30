import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistedHom
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.IrreducibleFiniteImage
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem q_real_gt : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one

theorem nrm_Phi_ne (Φ : x.W) (hΦ : deg Φ = -1) (t : ℝ) (ht : t ≠ 0) : ‖nrm (t : ℂ) Φ‖ ≠ 1 := by
  rw [norm_nrm, hΦ]
  push_cast
  rcases lt_or_gt_of_ne ht with h | h
  · exact (Real.one_lt_rpow q_real_gt (by linarith)).ne'
  · exact (Real.rpow_lt_one_of_one_lt_of_neg q_real_gt (by linarith)).ne

theorem small_nrm (Φ : x.W) (hΦ : deg Φ = -1) (t : ℝ) (ht : t ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : x.W, ‖nrm (t : ℂ) w‖ < ε := by
  have hq := q_real_gt (x := x)
  set b : ℝ := (x.q : ℝ) ^ (-|t|)
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by simp [ht])
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hb1
  refine ⟨Φ ^ (if 0 < t then (k : ℤ) else -(k : ℤ)), ?_⟩
  rw [norm_nrm, deg_zpow, hΦ]
  have : ((((if 0 < t then (k : ℤ) else -(k : ℤ)) * -1 : ℤ)) : ℝ) * t = -|t| * k := by
    split_ifs with h
    · rw [abs_of_pos h]; push_cast; ring
    · rw [abs_of_nonpos (not_lt.1 h)]; push_cast; ring
  rw [this, Real.rpow_mul (by linarith), Real.rpow_natCast]
  exact hk

theorem sum_le_card_mul_bound (C : ℝ) (f : Fin n → ℝ) (h : ∀ i, f i ≤ C) : ∑ i, f i ≤ n * C := by
  calc ∑ i, f i ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => h i
    _ = n * C := by simp

theorem twisted_hom_eq_bot_of_bounded (Φ : x.W) (hΦ : deg Φ = -1) (V : WD x n) (hb : ArtinGalois.ConverseMainTheoremsReduction.Bdd V) (t : ℝ) (ht : t ≠ 0) :
    HomT V (t : ℂ) = ⊥ := by
  obtain ⟨C, hC⟩ := hb
  rw [eq_bot_iff]
  intro M hM
  rw [Submodule.mem_bot]
  set K := ∑ a, ∑ b, ‖M a b‖
  have hK : ∀ a b, ‖M a b‖ ≤ K := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖M a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖M a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
  set C' := max C 0
  set L := ((n : ℝ) * C') * K * ((n : ℝ) * C')
  have hL : 0 ≤ L := by positivity
  have key : ∀ (w : x.W) a b, ‖M a b‖ ≤ ‖nrm (t : ℂ) w‖ * L := by
    intro w a b
    have e : M = nrm (t : ℂ) w • (V.ρ w⁻¹ * M * V.ρ w) := by
      have h1 := congrArg (V.ρ w⁻¹ * ·) (hM w)
      rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul, Matrix.mul_smul] at h1
      exact h1.trans (by rw [Matrix.mul_assoc])
    rw [e, Matrix.smul_apply, smul_eq_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_triple_mul_apply_le _ _ _ K hK a b).trans ?_
    have h1 : ∑ j, ‖V.ρ w⁻¹ a j‖ ≤ n * C' := sum_le_card_mul_bound C' _ fun j => (hC _ a j).trans (le_max_left _ _)
    have h2 : ∑ l, ‖V.ρ w l b‖ ≤ n * C' := sum_le_card_mul_bound C' _ fun l => (hC _ l b).trans (le_max_left _ _)
    have hK0 : 0 ≤ K := by positivity
    calc (∑ j, ‖V.ρ w⁻¹ a j‖) * K * (∑ l, ‖V.ρ w l b‖) ≤ (n * C') * K * (n * C') := by gcongr
      _ = L := rfl
  ext a b
  by_contra hne
  have hpos : 0 < ‖M a b‖ := norm_pos_iff.2 hne
  obtain ⟨w, hw⟩ := small_nrm Φ hΦ t ht (‖M a b‖ / (L + 1)) (by positivity)
  have := key w a b
  have h3 : ‖nrm (t : ℂ) w‖ * (L + 1) < ‖M a b‖ := by rwa [lt_div_iff₀ (by positivity)] at hw
  nlinarith [norm_nonneg (nrm (t : ℂ) w)]

theorem twisted_hom_eq_bot_of_irreducible (Φ : x.W) (hΦ : deg Φ = -1) (V : WD x n) (hV : V.Irr) (t : ℝ) (ht : t ≠ 0) :
    HomT V (t : ℂ) = ⊥ := by
  rw [eq_bot_iff]
  intro M hM
  rw [Submodule.mem_bot]
  have hS := hV.2 (LinearMap.ker M.mulVecLin) (fun w a ha => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
    have e : M * V.ρ w = (nrm (t : ℂ) w)⁻¹ • (V.ρ w * M) := by
      rw [hM w, smul_smul, inv_mul_cancel₀ (nrm_ne _ _), one_smul]
    rw [Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero, smul_zero])
  rcases hS with h | h
  · exfalso
    have hinj : Function.Injective M.mulVecLin := by rw [← LinearMap.ker_eq_bot]; exact h
    have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
    have hd : IsUnit (V.ρ Φ).det := by
      have : V.ρ Φ * V.ρ Φ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact Matrix.isUnit_det_of_right_inverse this
    have e := congrArg Matrix.det (hM Φ)
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Fintype.card_fin, mul_comm M.det] at e
    have e2 : nrm (t : ℂ) Φ ^ n = 1 := by
      have hX := (hd.mul hu).ne_zero
      exact mul_left_cancel₀ hX (by rw [mul_one, mul_comm]; exact e.symm)
    have := congrArg norm e2
    rw [norm_pow, norm_one] at this
    exact nrm_Phi_ne Φ hΦ t ht ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hV.1.ne').1 this)
  · apply toLin'_ext; intro a
    have : a ∈ LinearMap.ker M.mulVecLin := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rw [this, Matrix.zero_mulVec]

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist
