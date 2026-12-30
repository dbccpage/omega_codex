import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.DeterminantNormBound

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev pp (x : GL (Fin n) 𝕜) : ℝ := P (fun a b => x.val a b : Mx n 𝕜)

theorem norm_translate_le_and_norm_translate_inv_le {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (r : ℕ) (g : H) (B : ℝ)
    (hB : ∀ x (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C x → ‖w (g * j x)‖ ≤ B * C ^ r) (x : GL (Fin n) 𝕜) :
    ‖w (g * j x)‖ ≤ B * (n ! : ℝ) ^ r * (pp x * (1 + (md (dt x).val)⁻¹)) ^ ((n + 1) * r) ∧
    ‖w (g * j x⁻¹)‖ ≤ B * (n ! : ℝ) ^ r * (pp x * (1 + (md (dt x).val)⁻¹)) ^ ((n + 1) * r) := by
  have hf : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm0 : 0 ≤ (md (dt x).val)⁻¹ := (inv_pos.mpr (m_pos x)).le
  have hP : 1 ≤ pp x * (1 + (md (dt x).val)⁻¹) :=
    one_le_mul_of_one_le_of_one_le (P_one _) (by linarith)
  have hbn := GeneralLinearForms.Proofs₂.DeterminantAdjugateBound.bn x
  have hbn' : HasEntriesBoundedBy ((n ! : ℝ) * (pp x * (1 + (md (dt x).val)⁻¹)) ^ (n + 1)) x⁻¹ :=
    fun a b => ⟨(hbn a b).2, (hbn a b).1⟩
  have hC : 1 ≤ (n ! : ℝ) * (pp x * (1 + (md (dt x).val)⁻¹)) ^ (n + 1) :=
    one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hP)
  have e : B * ((n ! : ℝ) * (pp x * (1 + (md (dt x).val)⁻¹)) ^ (n + 1)) ^ r
      = B * (n ! : ℝ) ^ r * (pp x * (1 + (md (dt x).val)⁻¹)) ^ ((n + 1) * r) := by
    rw [mul_pow, ← pow_mul]; ring
  exact ⟨(hB x _ hC hbn).trans e.le, (hB x⁻¹ _ hC hbn').trans e.le⟩

theorem ineq (B A T K : ℝ) (hA : 1 ≤ A) (hT : 1 ≤ T) (hK : 0 ≤ K) (R : ℕ) :
    B * A ^ R * (K * T) ≤ |B| * K * (A * T) ^ (R + 1) := by
  have h1 : A ^ R ≤ A ^ (R + 1) := pow_le_pow_right₀ hA (Nat.le_succ R)
  have h2 : T ≤ T ^ (R + 1) := le_self_pow₀ hT (Nat.succ_ne_zero R)
  have h3 : 0 ≤ A ^ R := by positivity
  have h4 : 0 ≤ T := by linarith
  calc B * A ^ R * (K * T) ≤ |B| * A ^ R * (K * T) := by
        gcongr; exact le_abs_self B
    _ ≤ |B| * A ^ (R + 1) * (K * T ^ (R + 1)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

theorem igS [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ))
    (W χ : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (hχ : Continuous χ) (B : ℝ) (R : ℕ)
    (hb : ∀ x, ‖W x‖ ≤ B * (pp x * (1 + (md (dt x).val)⁻¹)) ^ R) (e : ℝ) (he : (n : ℝ) + R + 1 ≤ e)
    (hχn : ∀ x, ‖χ x‖ = md (dt x).val ^ e) : IGc μ (fun x => Ψ x.val * W x * χ x) := by
  set e' : ℝ := e - ((n + (R + 1) : ℕ) : ℝ) with he'
  have he0 : 0 ≤ e' := by rw [he']; push_cast; linarith
  set c : ℕ := ⌈e'⌉₊ with hc
  set K : ℝ := (n ! : ℝ) ^ dd 𝕜 with hK
  have hf : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hK1 : 1 ≤ K := one_le_pow₀ hf
  have hcM : Continuous fun x : GL (Fin n) 𝕜 => ((md (dt x).val ^ (n + (R + 1)) : ℝ) : ℂ) :=
    continuous_ofReal.comp (cm.pow _)
  have hM0 : ∀ x : GL (Fin n) 𝕜, ((md (dt x).val ^ (n + (R + 1)) : ℝ) : ℂ) ≠ 0 := fun x =>
    ofReal_ne_zero.mpr (pow_pos (m_pos x) _).ne'
  have key := core μ Ψ (fun x => W x * χ x / ((md (dt x).val ^ (n + (R + 1)) : ℝ) : ℂ))
    (fun x => ((md (dt x).val ^ (n + (R + 1)) : ℝ) : ℂ)) ((hW.mul hχ).div hcM hM0) hcM
    (|B| * K ^ c) 1 (1 + n * dd 𝕜 * c) (R + 1) ?_ ?_
  · have : (fun x : GL (Fin n) 𝕜 => Ψ x.val * (W x * χ x / ((md (dt x).val ^ (n + (R + 1)) : ℝ) : ℂ)) *
        ((md (dt x).val ^ (n + (R + 1)) : ℝ) : ℂ)) = fun x => Ψ x.val * W x * χ x := by
      funext x
      have := hM0 x
      field_simp
    rwa [this] at key
  · intro x
    have hm := m_pos x
    have hP1 : 1 ≤ pp x := P_one _
    have hA : 1 ≤ pp x * (1 + (md (dt x).val)⁻¹) :=
      one_le_mul_of_one_le_of_one_le hP1 (by linarith [(inv_pos.mpr hm).le])
    have h1 : md (dt x).val ^ e' ≤ K ^ c * (pp x ^ (n * dd 𝕜 * c)) := by
      have hmd : md (dt x).val ≤ K * pp x ^ (n * dd 𝕜) := md_det_le_factorial_pow_mul_P_pow (fun a b => x.val a b : Mx n 𝕜)
      have hKP : 1 ≤ K * pp x ^ (n * dd 𝕜) := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hP1)
      calc md (dt x).val ^ e' ≤ (K * pp x ^ (n * dd 𝕜)) ^ e' := Real.rpow_le_rpow hm.le hmd he0
        _ ≤ (K * pp x ^ (n * dd 𝕜)) ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hKP (Nat.le_ceil e')
        _ = _ := by rw [Real.rpow_natCast, mul_pow, ← pow_mul (pp x)]
    have h2 : ‖W x * χ x / ((md (dt x).val ^ (n + (R + 1)) : ℝ) : ℂ)‖ = ‖W x‖ * md (dt x).val ^ e' := by
      rw [norm_div, norm_mul, hχn, Complex.norm_real, Real.norm_of_nonneg (pow_pos hm _).le, he',
        Real.rpow_sub hm, Real.rpow_natCast]
      ring
    rw [h2]
    calc ‖W x‖ * md (dt x).val ^ e'
        ≤ (B * (pp x * (1 + (md (dt x).val)⁻¹)) ^ R) * (K ^ c * (pp x ^ (n * dd 𝕜 * c))) :=
          mul_le_mul (hb x) h1 (by positivity) ((norm_nonneg _).trans (hb x))
      _ ≤ |B| * K ^ c * ((pp x * (1 + (md (dt x).val)⁻¹)) * (pp x ^ (n * dd 𝕜 * c))) ^ (R + 1) :=
          ineq _ _ _ _ hA (one_le_pow₀ hP1) (by positivity) R
      _ = _ := by congr 2; ring
  · intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_pos (m_pos x) _).le, one_mul]

theorem igC [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ))
    (hΨ : Cpt Ψ)
    (W χ : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (hχ : Continuous χ) (B : ℝ) (R : ℕ)
    (hb : ∀ x, ‖W x‖ ≤ B * (pp x * (1 + (md (dt x).val)⁻¹)) ^ R) (e : ℝ)
    (hχn : ∀ x, ‖χ x‖ = md (dt x).val ^ e) : IGc μ (fun x => Ψ x.val * W x * χ x) := by
  set E : ℝ := max e ((n : ℝ) + R + 1) with hE
  set d : ℝ := E - e with hd
  have hd0 : 0 ≤ d := sub_nonneg.mpr (le_max_left _ _)
  have hI := igS μ Ψ W (fun x => χ x * ((md (dt x).val ^ d : ℝ) : ℂ)) hW (hχ.mul (cmr d)) B R hb E
    (le_max_right _ _) (fun x => by
      rw [norm_mul, hχn, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (m_pos x).le _),
        ← Real.rpow_add (m_pos x), hd]
      congr 1; ring)
  have hdet : Continuous fun y : Mx n 𝕜 => (of y).det :=
    (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) 𝕜 => y.det)
  have hmc : Continuous fun y : Mx n 𝕜 => md (of y).det := hdet.norm.pow _
  obtain ⟨c0, hc0, hlow⟩ := hΨ.2.1.isCompact.exists_forall_le' (f := fun y : Mx n 𝕜 => md (of y).det)
    hmc.continuousOn (a := 0) (fun y hy => by
      have h1 : (of y).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hΨ.2.2 hy)).ne_zero
      exact pow_pos (norm_pos_iff.mpr h1) _)
  have cv0 : Continuous (fun x : GL (Fin n) 𝕜 => (x.val : Matrix (Fin n) (Fin n) 𝕜)) := Units.continuous_val
  have hΨc : Continuous fun x : GL (Fin n) 𝕜 => Ψ x.val :=
    Continuous.comp (g := fun y : Mx n 𝕜 => Ψ y) Ψ.continuous cv0
  have hF : Continuous fun x : GL (Fin n) 𝕜 => Ψ x.val * W x * χ x := (hΨc.mul hW).mul hχ
  unfold IGc at hI ⊢
  refine (hI.norm.const_mul (c0 ^ (-d))).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((measurable_extendByZero₂ _ hF).div
      ((Complex.measurable_ofReal.comp hmc.measurable).pow_const n)).aestronglyMeasurable
  · by_cases h : IsUnit (of y)
    · simp only [ex0, dif_pos h]
      rw [norm_div, norm_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have hdu : md (dt h.unit).val = md (of y).det := rfl
      have hΨu : Ψ h.unit.val = Ψ y := rfl
      by_cases h0 : Ψ y = 0
      · rw [hΨu, h0]; simp
      · have hy : y ∈ tsupport Ψ := subset_tsupport _ h0
        have h1 : c0 ^ d ≤ md (dt h.unit).val ^ d := by
          rw [hdu]; exact Real.rpow_le_rpow hc0.le (hlow y hy) hd0
        have h2 : 1 ≤ c0 ^ (-d) * md (dt h.unit).val ^ d := by
          rw [Real.rpow_neg hc0.le]
          have := Real.rpow_pos_of_pos hc0 d
          rw [inv_mul_eq_div, one_le_div this]
          exact h1
        rw [← mul_assoc, norm_mul _ (((md (dt h.unit).val ^ d : ℝ) : ℂ)), Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (m_pos _).le _)]
        calc ‖Ψ h.unit.val * W h.unit * χ h.unit‖ = ‖Ψ h.unit.val * W h.unit * χ h.unit‖ * 1 := (mul_one _).symm
          _ ≤ ‖Ψ h.unit.val * W h.unit * χ h.unit‖ * (c0 ^ (-d) * md (dt h.unit).val ^ d) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = _ := by ring
    · simp [ex0, h]

end GeneralLinearForms.Proofs₂.LocalZetaEquation
