import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.AngularPart

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

theorem quasiChar_int_zero_eq_zpow (i : ℤ) (t : 𝕜ˣ) : ch (i, 0) t = w t ^ i := by simp [quasiChar_eq_zpow_mul_exp]

section
variable (h : St_rc)
include h
theorem w_sq (him : ∀ x : 𝕜, RCLike.im x = 0) (t : 𝕜ˣ) : w t ^ 2 = 1 := by
  have hc : cc t.val = (RCLike.re t.val : ℂ) := by simp [cc, him]
  have hn : ‖t.val‖ = |RCLike.re t.val| := by rw [← nrm h, hc, norm_real, Real.norm_eq_abs]
  have h0 : RCLike.re t.val ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hn; exact t.ne_zero (norm_eq_zero.1 hn)
  rw [w, hc, hn, div_pow, ← ofReal_pow, ← ofReal_pow, sq_abs, div_self]
  exact ofReal_ne_zero.2 (pow_ne_zero _ h0)

theorem wt0 (i : ℤ) (t : 𝕜ˣ) (hw : wt 𝕜 i = 0) : ch (i, 0) t = 1 := by
  rw [quasiChar_int_zero_eq_zpow]
  rcases (h 𝕜).2.2.2 with ⟨hd, him⟩ | ⟨hd, -⟩
  · simp only [wt, hd, if_true] at hw
    obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    have h2 : w t ^ (2 : ℤ) = 1 := by exact_mod_cast w_sq h him t
    rw [_root_.zpow_mul, h2, _root_.one_zpow]
  · simp only [wt, hd] at hw
    have : i = 0 := by simpa using hw
    simp [this]

theorem wt1 (i : ℤ) (hw : wt 𝕜 i ≠ 0) : ∃ u : 𝕜ˣ, ‖u.val‖ = 1 ∧ ch (i, 0) u ≠ 1 := by
  rcases (h 𝕜).2.2.2 with ⟨hd, -⟩ | ⟨hd, hb⟩
  · simp only [wt, hd, if_true] at hw
    have ho : Odd i := ⟨i / 2, by omega⟩
    refine ⟨-1, by simp, ?_⟩
    have : w (-1 : 𝕜ˣ) = -1 := by simp [w, cc]
    rw [quasiChar_int_zero_eq_zpow, this, ho.neg_one_zpow]; norm_num
  · simp only [wt, hd] at hw
    have hi : i ≠ 0 := by simpa using hw
    obtain ⟨u0, hu0⟩ := hb.2 (exp ((Real.pi / i : ℝ) * I))
    have hn : ‖u0‖ = 1 := by rw [← nrm h, hu0, norm_exp_ofReal_mul_I]
    have hne : u0 ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
    refine ⟨Units.mk0 u0 hne, hn, ?_⟩
    have hw : w (Units.mk0 u0 hne) = exp ((Real.pi / i : ℝ) * I) := by simp [w, hn, hu0]
    rw [quasiChar_int_zero_eq_zpow, hw, ← exp_int_mul]
    have hic : (i : ℂ) ≠ 0 := by exact_mod_cast hi
    have : (i : ℂ) * (((Real.pi / i : ℝ) : ℂ) * I) = Real.pi * I := by
      push_cast; field_simp
    rw [this, exp_pi_mul_I]; norm_num

theorem decayKernel_mul_quasiChar {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (x : CharacterEntry) : IsRapidDecayAtZeroAndInfinity fun t => k t * ch x t := by
  refine ⟨hk.1.mul (continuous_quasiChar h x), fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 (σ - x.2.re)
  refine ⟨C, fun t => ?_⟩
  rw [norm_mul, norm_quasiChar h]
  calc ‖k t‖ * md t.val ^ x.2.re ≤ C * md t.val ^ (σ - x.2.re) * md t.val ^ x.2.re :=
        mul_le_mul_of_nonneg_right (hC t) (Real.rpow_nonneg (modulus_units_pos t).le _)
    _ = C * md t.val ^ σ := by rw [mul_assoc, ← Real.rpow_add (modulus_units_pos t), sub_add_cancel]

theorem decayKernel_div_quasiChar {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (x : CharacterEntry) : IsRapidDecayAtZeroAndInfinity fun t => k t / ch x t := by
  have := decayKernel_mul_quasiChar h hk (-x)
  simpa only [quasiChar_neg h, ← div_eq_mul_inv] using this
end

theorem decayKernel_comp_mul_left {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (a : 𝕜ˣ) : IsRapidDecayAtZeroAndInfinity fun t => k (a * t) := by
  refine ⟨hk.1.comp (continuous_const.mul continuous_id), fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 σ
  refine ⟨C * md a.val ^ σ, fun t => (hC (a * t)).trans_eq ?_⟩
  rw [Units.val_mul, modulus_map_mul, Real.mul_rpow (modulus_units_pos a).le (modulus_units_pos t).le, mul_assoc]

theorem kd_comp_const_div {k : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (a : 𝕜ˣ) : IsRapidDecayAtZeroAndInfinity fun t => k (a / t) := by
  refine ⟨hk.1.comp (continuous_const.div' continuous_id), fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 (-σ)
  refine ⟨C * md a.val ^ (-σ), fun t => (hC (a / t)).trans_eq ?_⟩
  rw [div_eq_mul_inv, Units.val_mul, modulus_map_mul, modulus_units_inv, Real.mul_rpow (modulus_units_pos a).le (inv_pos.2 (modulus_units_pos t)).le,
    Real.inv_rpow (modulus_units_pos t).le, Real.rpow_neg (modulus_units_pos t).le, inv_inv, mul_assoc]

theorem decayKernel_add {k k' : 𝕜ˣ → ℂ} (hk : IsRapidDecayAtZeroAndInfinity k) (hk' : IsRapidDecayAtZeroAndInfinity k') : IsRapidDecayAtZeroAndInfinity fun t => k t + k' t := by
  refine ⟨hk.1.add hk'.1, fun σ => ?_⟩
  obtain ⟨C, hC⟩ := hk.2 σ
  obtain ⟨C', hC'⟩ := hk'.2 σ
  refine ⟨C + C', fun t => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hC t) (hC' t)

theorem main : St_rc → ModulusCharacterKernelRules := fun h _ _ =>
  ⟨modulus_map_mul, fun _ => md_pos, continuous_modulus₆,
   fun x => ⟨continuous_quasiChar h x, quasiChar_apply_one h x, fun t u => ⟨quasiChar_apply_mul h x t u, quasiChar_ne_zero h x t, quasiChar_apply_inv h x t, quasiChar_neg h x t,
     norm_quasiChar h x t, quasiChar_eq_angular_mul_exp_log_modulus h x t⟩⟩,
   quasiChar_add h, wt0 h, wt1 h,
   fun _ hk => ⟨decayKernel_mul_quasiChar h hk, decayKernel_div_quasiChar h hk, decayKernel_comp_mul_left hk, kd_comp_const_div hk, fun _ hk' => decayKernel_add hk hk'⟩⟩
end GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties
