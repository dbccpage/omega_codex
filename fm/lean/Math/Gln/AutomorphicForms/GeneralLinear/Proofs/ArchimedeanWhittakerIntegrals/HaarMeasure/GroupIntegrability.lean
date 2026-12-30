import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarGroupIntegrability
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem lift {X p mi c B : ℝ} {a N r q : ℕ} (hX0 : 0 ≤ X) (hX : X ≤ c * (p ^ a * (1 + mi))) (hc : 1 ≤ c) (hp : 1 ≤ p)
    (hmi : 0 ≤ mi) (haN : a ≤ N) (hrq : r ≤ q) : B * X ^ r ≤ |B| * c ^ q * (p ^ N * (1 + mi)) ^ q := by
  have h1 : X ≤ c * (p ^ N * (1 + mi)) := hX.trans (by gcongr)
  have h2 : 1 ≤ c * (p ^ N * (1 + mi)) :=
    one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (by linarith))
  calc B * X ^ r ≤ |B| * X ^ r := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
    _ ≤ |B| * (c * (p ^ N * (1 + mi))) ^ r := by gcongr
    _ ≤ |B| * (c * (p ^ N * (1 + mi))) ^ q := by gcongr
    _ = _ := by rw [mul_pow]; ring

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem m_pos (x : GL (Fin n) 𝕜) : 0 < md (dt x).val := by
  unfold md; exact pow_pos (norm_pos_iff.2 (dt x).ne_zero) _

theorem m_inv (x : GL (Fin n) 𝕜) : md (dt x⁻¹).val = (md (dt x).val)⁻¹ := by
  have : dt x⁻¹ = (dt x)⁻¹ := by unfold dt; exact map_inv _ _
  rw [this, Units.val_inv_eq_inv_val]; unfold md; rw [norm_inv, inv_pow]

theorem m_inv' (x : GL (Fin n) 𝕜) : md ((dt x)⁻¹).val = (md (dt x).val)⁻¹ := by
  rw [Units.val_inv_eq_inv_val]; unfold md; rw [norm_inv, inv_pow]

theorem X2 (x : GL (Fin n) 𝕜) :
    (1 + ‖(fun a b => x⁻¹.val a b : Mx n 𝕜)‖) * (1 + (md (dt x⁻¹).val)⁻¹) ≤
      (4 * n ! * (n ! : ℝ) ^ dd 𝕜) * (P (fun a b => x.val a b : Mx n 𝕜) ^ (n + n * dd 𝕜) * (1 + (md (dt x).val)⁻¹)) := by
  rw [m_inv, inv_inv]
  have hm := m_pos x
  have h1 := inv_P x
  have h2 : md (dt x).val ≤ _ := md_det_le_factorial_pow_mul_P_pow (fun a b => x.val a b : Mx n 𝕜)
  have hp := P_one (fun a b => x.val a b : Mx n 𝕜)
  set p := P (fun a b => x.val a b : Mx n 𝕜)
  set m := md (dt x).val
  have hf : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have a1 : 1 ≤ n ! * p ^ n * (1 + m⁻¹) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hp)) (by linarith)
  have a2 : 1 ≤ (n ! : ℝ) ^ dd 𝕜 * p ^ (n * dd 𝕜) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hf) (one_le_pow₀ hp)
  calc (1 + ‖(fun a b => x⁻¹.val a b : Mx n 𝕜)‖) * (1 + m)
      ≤ (2 * (n ! * p ^ n * (1 + m⁻¹))) * (2 * ((n ! : ℝ) ^ dd 𝕜 * p ^ (n * dd 𝕜))) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem continuous_detUnit₄ : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) := by
  have h : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin n) 𝕜 → 𝕜ˣ) := Matrix.GeneralLinearGroup.continuous_det
  exact h

theorem cm : Continuous (fun x : GL (Fin n) 𝕜 => md (dt x).val) := by
  have h1 : Continuous (fun x : GL (Fin n) 𝕜 => (dt x).val) := Units.continuous_val.comp continuous_detUnit₄
  have h2 : Continuous (fun x : GL (Fin n) 𝕜 => ‖(dt x).val‖ ^ dd 𝕜) := h1.norm.pow _
  exact h2

theorem cmr (ρ : ℝ) : Continuous (fun x : GL (Fin n) 𝕜 => ((md (dt x).val ^ ρ : ℝ) : ℂ)) :=
  continuous_ofReal.comp (cm.rpow_const fun x => Or.inl (m_pos x).ne')

theorem main : ModulusCharacterKernelRules → ModerateGrowthTranslateBound → St_gi := by
  intro _ hlgb 𝕜 _ _ _ μ hμ n H _ j w hLG ρ Ψ g
  have := hμ
  obtain ⟨r, hr⟩ := hlgb 𝕜 n H j w hLG
  obtain ⟨B, hB⟩ := hr g
  obtain ⟨r', hLG'⟩ := hLG
  have cW1 : Continuous fun x => w (g * j x) := (hLG' g).1
  have cW2 : Continuous fun x : GL (Fin n) 𝕜 => w (g * j x⁻¹) := cW1.comp continuous_inv
  set N := n + n * dd 𝕜 + 1 with hN
  set q := r + (⌈|ρ|⌉₊ + 1) with hq
  set c : ℝ := 4 * n ! * (n ! : ℝ) ^ dd 𝕜 with hc
  have hf : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  have hc1 : 1 ≤ c := by
    have := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hf (n := dd 𝕜))
    rw [hc]; linarith
  have b1 : ∀ x : GL (Fin n) 𝕜, ‖w (g * j x)‖ ≤ |B| * 1 ^ q *
      (P (fun a b => x.val a b : Mx n 𝕜) ^ N * (1 + (md (dt x).val)⁻¹)) ^ q := fun x =>
    (hB x).trans (lift (a := 1) (by have := (m_pos x).le; positivity) (by rw [one_mul, pow_one]; rfl) le_rfl (P_one _)
      (inv_nonneg.2 (m_pos x).le) (by omega) (by omega))
  have b2 : ∀ x : GL (Fin n) 𝕜, ‖w (g * j x⁻¹)‖ ≤ |B| * c ^ q *
      (P (fun a b => x.val a b : Mx n 𝕜) ^ N * (1 + (md (dt x).val)⁻¹)) ^ q := fun x =>
    (hB x⁻¹).trans (lift (by have := (m_pos x⁻¹).le; positivity) (X2 x) hc1 (P_one _)
      (inv_nonneg.2 (m_pos x).le) (by omega) (by omega))
  set σ : ℝ := ((n + q : ℕ) : ℝ) - ρ with hσ
  have hσ0 : 0 < σ := by
    have h1 : |ρ| ≤ ⌈|ρ|⌉₊ := Nat.le_ceil _
    have h2 := le_abs_self ρ
    rw [hσ, hq]; push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have e0 : ∀ x : GL (Fin n) 𝕜, md (dt x).val ^ (σ + ρ) = md (dt x).val ^ (n + q) := fun x => by
    rw [hσ, sub_add_cancel, Real.rpow_natCast]
  have k1 : ∀ x : GL (Fin n) 𝕜, ‖((md (dt x).val ^ (σ + ρ) : ℝ) : ℂ)‖ ≤ 1 * md (dt x).val ^ (n + q) := fun x => by
    rw [e0, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (m_pos x).le _), one_mul]
  refine ⟨σ, hσ0, core μ Ψ _ _ cW1 (cmr _) _ 1 N q b1 k1, core μ Ψ _ _ cW2 (cmr _) _ 1 N q b2 k1, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hk.2 σ
    have := core μ Ψ _ (fun x => k (dt x) * ((md (dt x).val ^ ρ : ℝ) : ℂ)) cW1 ((hk.1.comp continuous_detUnit₄).mul (cmr ρ)) _ C N q b1 (fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (m_pos x).le _), ← e0, Real.rpow_add (m_pos x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC _) (Real.rpow_nonneg (m_pos x).le _))
    simpa only [mul_assoc] using this
  · obtain ⟨C, hC⟩ := hk.2 (-σ)
    have := core μ Ψ _ (fun x => k (dt x)⁻¹ * ((md (dt x).val ^ ρ : ℝ) : ℂ)) cW2 ((hk.1.comp continuous_detUnit₄.inv).mul (cmr ρ)) _ C N q b2 (fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (m_pos x).le _), ← e0, Real.rpow_add (m_pos x), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (m_pos x).le _)
      have := hC (dt x)⁻¹
      rwa [m_inv', Real.inv_rpow (m_pos x).le, Real.rpow_neg (m_pos x).le, inv_inv] at this)
    simpa only [mul_assoc] using this

end GeneralLinearForms.Proofs₂.HaarGroupIntegrability
