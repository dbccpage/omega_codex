import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.BumpFunction

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorGrowth
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35

theorem mul_cexp_div_cexp_mul_cexp_eq (b c0 v s : ℂ) (L c : ℝ) (h0 : c0 ≠ 0) :
    b * (c0 * cexp (I * (s.im : ℝ) * L)) * v / (c0 * cexp (s * L)) * cexp (L * c) = b * v * cexp (L * (c - s.re)) := by
  have e : cexp ((L : ℂ) * (c - s.re)) = cexp (L * c) * cexp (I * (s.im : ℝ) * L) / cexp (s * L) := by
    rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1
    conv_rhs => rw [← Complex.re_add_im s]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    push_cast; ring
  rw [e]
  have := Complex.exp_ne_zero (s * L)
  field_simp

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → TwistedBumpIsFourierTransform → MellinZetaFunctionalEquation → MellinRatioVerticalStripGrowth := by
  intro hch hft hzz 𝕜 _ _ _ μ n H _ j w hSD hLG hw
  have hμ := hSD.1
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hw
  have hg0 : w g0 ≠ 0 := hg0
  obtain ⟨_, _, _, hx, _, _, _, _⟩ := hch 𝕜
  obtain ⟨r, hr⟩ := GeneralLinearForms.Proofs₂.DeterminantAdjugateBound.main 𝕜 n H j w hLG
  obtain ⟨B, hB⟩ := hr g0
  obtain ⟨σz, hσz⟩ := hzz 𝕜 μ n H j w hμ hLG
  obtain ⟨_, hLG'⟩ := hLG
  have hV : Continuous (fun y : GL (Fin n) 𝕜 => w (g0 * j y⁻¹)) := (hLG' g0).1.comp continuous_inv
  have hV1 : (fun y : GL (Fin n) 𝕜 => w (g0 * j y⁻¹)) 1 ≠ 0 := by simpa using hg0
  obtain ⟨β₀, b1, b2, b3, b4, b5, b6⟩ := bump μ _ hV hV1
  have hU : ∀ x, β₀ x ≠ 0 → IsUnit (of x) := fun x hx => b5 (subset_tsupport _ hx)
  set β : Mx n 𝕜 → ℂ := fun x => (β₀ x : ℂ) with hβ
  have hβs : ContDiff ℝ (⊤ : ℕ∞) β := Complex.ofRealCLM.contDiff.comp b1
  have hβc : Cpt β := by
    refine ⟨hβs.continuous, b2.comp_left Complex.ofReal_zero, ?_⟩
    refine (closure_mono fun x hx => ?_).trans b5
    intro h; exact hx (by simp [hβ, h])
  set c : ℝ := ((n : ℝ) + 1) / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨max σz (r + c), fun a b ha => ?_⟩
  obtain ⟨N, K, hK0, hup⟩ := upper μ (fun y => w (g0 * j y)) B r ⌈|b|⌉₊ hB
  obtain ⟨δ, hδ, hlow⟩ := lower μ _ hV β₀ b1.continuous b2 b3 b4 b6 hU hV1 (c + |a| + |b|)
  refine ⟨N, fun kL kR hL hR hFE i => ?_⟩
  obtain ⟨C, hC⟩ := hft 𝕜 μ n β i N hSD hβc hβs
  refine ⟨C * K / δ, fun s h1 h2 => ?_⟩
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := hC s.im
  have hFm : MatrixFourierTransform₂ μ Ψ = fun y => β y * ex0 (fun g => ch (i, I * (s.im : ℝ)) (dt g)) y := funext hΨ1
  have hcp : Cpt (MatrixFourierTransform₂ μ Ψ) := by
    rw [hFm]; exact cpt_mul β hβc _ ((hx _).1.comp continuous_detUnit₄)
  have hs1 : σz < s.re := lt_of_lt_of_le ((le_max_left _ _).trans_lt ha) h1
  have hs2 : r + c < s.re := lt_of_lt_of_le ((le_max_right _ _).trans_lt ha) h1
  have hz := hσz kL kR hL hR hFE Ψ (i, s) g0 (Or.inr ⟨hcp, hs1⟩)
  have hR1 : GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) (i, s) g0 =
      GeneralLinearIntegral μ (fun y => (β₀ y.val : ℂ) * (fun y : GL (Fin n) 𝕜 => w (g0 * j y⁻¹)) y * ((md (dt y).val ^ (c - s.re) : ℝ) : ℂ)) := by
    unfold GodementJacquetIntegralRight
    congr 1; funext y
    have hm := m_pos y
    rw [hFm]
    simp only
    rw [extendZero_apply_val, ((hx (i, I * (s.im : ℝ))).2.2 (dt y) (dt y)).2.2.2.2.2, ((hx (i, s)).2.2 (dt y) (dt y)).2.2.2.2.2,
      Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hm]
    push_cast
    have hcc : (((n : ℂ) + 1) / 2) = (c : ℂ) := by rw [hc]; push_cast; ring
    rw [hcc]
    exact mul_cexp_div_cexp_mul_cexp_eq _ _ _ s _ c ((hx (i, 0)).2.2 (dt y) (dt y)).2.1
  have hR2 : δ ≤ ‖GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) (i, s) g0‖ := by
    rw [hR1]; apply hlow
    have : |s.re| ≤ |a| + |b| := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le a, abs_nonneg b]
      · linarith [le_abs_self b, abs_nonneg a]
    calc |c - s.re| ≤ |c| + |s.re| := abs_sub _ _
      _ ≤ c + |a| + |b| := by rw [abs_of_nonneg hc0]; linarith
  have hL1 : ‖GodementJacquetIntegralLeft μ j w Ψ (i, s) g0‖ ≤ C * (1 + |s.im|) ^ N * K := by
    unfold GodementJacquetIntegralLeft
    refine hup Ψ _ (s.re - c) _ hΨ2 (by linarith) ?_ fun y => le_of_eq ?_
    · have := Nat.le_ceil |b|
      linarith [le_abs_self b]
    · have hm := m_pos y
      rw [norm_mul, norm_mul, norm_mul, ((hx (i, s)).2.2 (dt y) (dt y)).2.2.2.2.1, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)]
      have : md (dt y).val ^ (s.re - c) = md (dt y).val ^ s.re * md (dt y).val ^ (((n : ℝ) - 1) / 2) / md (dt y).val ^ n := by
        rw [← Real.rpow_add hm, ← Real.rpow_natCast, ← Real.rpow_sub hm]; congr 1; rw [hc]; ring
      rw [this]; simp only; ring
  have h3 : ‖UnitsMellinTransform μ kR (i, s)‖ * δ ≤ ‖UnitsMellinTransform μ kL (i, s)‖ * (C * (1 + |s.im|) ^ N * K) := by
    calc ‖UnitsMellinTransform μ kR (i, s)‖ * δ ≤ ‖UnitsMellinTransform μ kR (i, s)‖ * ‖GodementJacquetIntegralRight μ j w (MatrixFourierTransform₂ μ Ψ) (i, s) g0‖ := mul_le_mul_of_nonneg_left hR2 (norm_nonneg _)
      _ = ‖UnitsMellinTransform μ kL (i, s)‖ * ‖GodementJacquetIntegralLeft μ j w Ψ (i, s) g0‖ := by rw [← norm_mul, ← norm_mul, hz]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL1 (norm_nonneg _)
  have e : C * K / δ * (1 + |s.im|) ^ N * ‖UnitsMellinTransform μ kL (i, s)‖ = ‖UnitsMellinTransform μ kL (i, s)‖ * (C * (1 + |s.im|) ^ N * K) / δ := by ring
  rw [e, le_div_iff₀ hδ]
  exact h3

end GeneralLinearForms.Proofs₂.GammaFactorGrowth
