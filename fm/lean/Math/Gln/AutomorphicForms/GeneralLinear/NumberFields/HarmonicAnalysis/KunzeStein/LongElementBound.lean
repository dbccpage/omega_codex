import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.FlagVarietyLines
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
open cond
namespace flag
theorem step (L : LF τ d Kp) (hs : St_step τ d) (hu : St_uni τ d n) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (l : List (Fin n)) :
    ∃ C < ∞, ∀ f G : 𝔾 → ℝ≥0∞, Measurable f → Measurable G →
      Measurable (l.foldr (fun i => R τ d n i (z * ((n : ℝ) - i.val))) f) ∧ Measurable (l.foldr (fun i => R τ d n i (1 * ((n : ℝ) - i.val))) G) ∧
      ∫⁻ v, (l.foldr (fun i => R τ d n i (z * ((n : ℝ) - i.val))) f v / l.foldr (fun i => R τ d n i (1 * ((n : ℝ) - i.val))) G v ^ z) ^ (2 / (1 - z)) ∂dv τ n ≤
        C * ∫⁻ v, (f v / G v ^ z) ^ (2 / (1 - z)) ∂dv τ n := by
  induction l with
  | nil => exact ⟨1, ENNReal.one_lt_top, fun f G hf hG => ⟨hf, hG, by simp⟩⟩
  | cons i l ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨B, hB, h⟩ := hs z hz (n - i.val) (Nat.sub_pos_of_lt i.2)
    refine ⟨B * C, ENNReal.mul_lt_top hB hC, fun f G hf hG => ?_⟩
    obtain ⟨h1, h2, h3⟩ := ih f G hf hG
    simp only [List.foldr_cons]
    have h4 := R_meas L i (z * ((n : ℝ) - i.val)) h1
    have h5 := R_meas L i (1 * ((n : ℝ) - i.val)) h2
    refine ⟨h4, h5, le_trans ?_ ((mul_le_mul_right h3 B).trans_eq (mul_assoc _ _ _).symm)⟩
    refine mono L hu i ((h4.fun_div (h5.pow_const _)).pow_const _) ((h1.fun_div (h2.pow_const _)).pow_const _) B fun v => ?_
    have hv : Measurable fun t : K => v * gl n (transvection i.succ i.castSucc t) := (measurable_gl_transvection _ _).const_mul v
    have := h _ _ (h1.fun_comp hv) (h2.fun_comp hv)
    rw [Nat.cast_sub i.2.le] at this
    rw [R_one, R_one]
    simpa only [R_line L, one_mul] using this
end flag

theorem flag (L : LF τ d Kp) (hs : St_step τ d) (hu : St_uni τ d n) (hw : St_word τ d n) (hh : HerzMajorant τ d n) : St_flag τ d n := by
  rintro θ ⟨h0, h1⟩
  have h2 : 0 < 1 - θ := by linarith
  have h3 : 0 ≤ θ := by linarith
  obtain ⟨C, hC, h⟩ := flag.step L hs hu (z := 2 * θ - 1) ⟨by linarith, by linarith⟩ (word n)
  refine ⟨C ^ (1 - θ), ENNReal.rpow_lt_top_of_nonneg h2.le hC.ne, fun μ ⟨hμ, hi⟩ => ?_⟩
  have hp := isBorelEquivariant_rpow hμ h3
  obtain ⟨hm, -, hb⟩ := h _ μ hp.1 hμ.1
  have e1 := hw 1 μ (by rwa [one_smul])
  have eP : 2 / (1 - (2 * θ - 1)) = (1 - θ)⁻¹ := by rw [show 1 - (2 * θ - 1) = 2 * (1 - θ) by ring]; field_simp
  simp only [← e1, (hh.1 μ hμ _).2, hi, ENNReal.one_rpow, div_one, eP] at hb
  have hq : ∫⁻ v, (μ v ^ θ / μ v ^ (2 * θ - 1)) ^ (1 - θ)⁻¹ ∂dv τ n ≤ 1 := by
    refine (lintegral_mono fun v => ?_).trans_eq hi
    by_cases a : μ v = 0
    · rw [a, ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_div, ENNReal.zero_rpow_of_pos (inv_pos.2 h2)]
    by_cases b : μ v = ∞
    · rw [b]; exact le_top
    rw [← ENNReal.rpow_sub _ _ a b, ← ENNReal.rpow_mul, show θ - (2 * θ - 1) = 1 - θ by ring, mul_inv_cancel₀ h2.ne', ENNReal.rpow_one]
  replace hb := hb.trans ((mul_le_mul_right hq C).trans_eq (mul_one C))
  have hol := ENNReal.lintegral_mul_norm_pow_le (μ := dv τ n) hμ.1.aemeasurable (hm.pow_const (1 - θ)⁻¹).aemeasurable h3 h2.le (by ring)
  rw [hi, ENNReal.one_rpow, one_mul] at hol
  refine le_trans (le_of_eq (lintegral_congr fun v => ?_)) (hol.trans (ENNReal.rpow_le_rpow hb h2.le))
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ h2.ne', ENNReal.rpow_one, ← hw _ _ hp v,
    ← lintegral_const_mul _ (hp.1.fun_comp ((measurable_const_mul v).mul_const _))]
  refine lintegral_congr_ae (ae_uni.mono fun y hy => ?_)
  simp only [DD, ENNReal.mul_rpow_of_nonneg _ _ h3, isBorelEquivariant_mul_unipotent hμ v hy]
end GeneralLinearForms.KunzeStein
