import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SmallParameterRegular
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.RegularOfSmall
variable {x : LocalCorrespondence.LF}

theorem q_gt_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := by
    unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h1 : x.q ≠ 1 := by
    unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  omega

theorem q_ne_zero (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have := q_gt_one x; exact_mod_cast (show x.q ≠ 0 by omega)

theorem nrm_ne_zero (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm; rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q_ne_zero x h.1

theorem nrm_add (s t : ℂ) (w : x.W) : nrm (s + t) w = nrm s w * nrm t w := by
  unfold LocalCorrespondence.LF.nrm; rw [mul_add, Complex.cpow_add _ _ (q_ne_zero x)]

theorem nrm_zero (w : x.W) : nrm 0 w = 1 := by
  unfold LocalCorrespondence.LF.nrm; simp

theorem nrm_nat (a : ℕ) (w : x.W) : nrm (a : ℂ) w = nrm 1 w ^ a := by
  induction a with
  | zero => simp [nrm_zero]
  | succ a ih => rw [Nat.cast_succ, nrm_add, ih, pow_succ]

theorem norm_nrm (s : ℝ) (w : x.W) : ‖nrm (s : ℂ) w‖ = (x.q : ℝ) ^ ((deg w : ℝ) * s) := by
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.norm_natCast_cpow_of_pos (by have := q_gt_one x; omega)]
  congr 1; simp

theorem schur_det {a b : ℕ} (A : x.W → Mat a) (B : x.W → Mat b)
    (hA : ∀ S : Submodule ℂ (Fin a → ℂ), (∀ w, ∀ v ∈ S, A w *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hB : ∀ S : Submodule ℂ (Fin b → ℂ), (∀ w, ∀ v ∈ S, B w *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    (cA cB : x.W → ℂ) (hcA : ∀ w, cA w ≠ 0) (hcB : ∀ w, cB w ≠ 0)
    (Y : (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ)) (hY : ∀ w v, cB w • (B w *ᵥ Y v) = cA w • Y (A w *ᵥ v))
    (hne : Y ≠ 0) : a = b ∧ ∀ w, ‖cB w‖ ^ a * ‖(B w).det‖ = ‖cA w‖ ^ a * ‖(A w).det‖ := by
  have hker : LinearMap.ker Y = ⊥ := by
    rcases hA (LinearMap.ker Y) (fun w v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      have := hY w v
      rw [hv, mulVec_zero, smul_zero] at this
      exact (smul_eq_zero.mp this.symm).resolve_left (hcA w)) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hne
  have hran : LinearMap.range Y = ⊤ := by
    rcases hB (LinearMap.range Y) (fun w u hu => by
      obtain ⟨v, rfl⟩ := hu
      refine ⟨(cB w)⁻¹ • cA w • A w *ᵥ v, ?_⟩
      rw [map_smul, map_smul, ← hY w v, smul_smul, inv_mul_cancel₀ (hcB w), one_smul]) with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hne
    · exact h
  have hinj : Function.Injective Y := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective Y := LinearMap.range_eq_top.mp hran
  let e := LinearEquiv.ofBijective Y ⟨hinj, hsurj⟩
  have hab : a = b := by
    have := e.finrank_eq; simpa using this
  subst hab
  refine ⟨rfl, fun w => ?_⟩
  have hconj : Matrix.toLin' (B w) = (cA w / cB w) •
      ((e : (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ)) ∘ₗ Matrix.toLin' (A w) ∘ₗ (e.symm : (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ))) := by
    apply LinearMap.ext; intro u
    obtain ⟨v, rfl⟩ := e.surjective u
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    show B w *ᵥ Y v = (cA w / cB w) • Y (A w *ᵥ v)
    rw [div_eq_inv_mul, mul_smul, ← hY w v, smul_smul, inv_mul_cancel₀ (hcB w), one_smul]
  have hd := congrArg LinearMap.det hconj
  rw [LinearMap.det_toLin', LinearMap.det_smul, LinearMap.det_conj, LinearMap.det_toLin',
    Module.finrank_fin_fun] at hd
  have hb : ‖cB w‖ ≠ 0 := norm_ne_zero_iff.mpr (hcB w)
  rw [hd, norm_mul, norm_pow, norm_div, div_pow]
  field_simp

end ArtinGaloisProofs.RegularOfSmall
