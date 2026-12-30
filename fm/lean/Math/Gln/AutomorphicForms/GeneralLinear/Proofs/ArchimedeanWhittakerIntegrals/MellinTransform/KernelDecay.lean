import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex MeasureTheory Set
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinKernelDecay
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem gI : Integrable fun y : ℝ => Real.exp (-y ^ 2 / 2) := by
  have h := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun y => ?_)
  show Real.exp _ = Real.exp _
  congr 1; ring

theorem norm_exp_add_mul_I_mul (σ y l : ℝ) : ‖exp (((σ : ℂ) + y * I) * l)‖ = Real.exp (σ * l) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem pt (E : ℂ → ℂ) (σ C : ℝ) (hC : ∀ s : ℂ, σ ≤ s.re → s.re ≤ σ → ‖E s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) (y l : ℝ) :
    ‖E ((σ : ℂ) + y * I) * exp (((σ : ℂ) + y * I) * l)‖ ≤ C * Real.exp (-y ^ 2 / 2) * Real.exp (σ * l) := by
  rw [norm_mul, norm_exp_add_mul_I_mul]
  have h := hC ((σ : ℂ) + y * I) (by simp) (by simp)
  have e : ((σ : ℂ) + y * I).im = y := by simp
  rw [e] at h
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem core (hsh : St_sh) (E : ℂ → ℂ) (hd : Differentiable ℂ E)
    (hb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) :
    (Continuous fun l : ℝ => ∫ y : ℝ, E (y * I) * exp (y * I * l)) ∧
    (∀ σ l : ℝ, ∫ y : ℝ, E (y * I) * exp (y * I * l) = ∫ y : ℝ, E (σ + y * I) * exp ((σ + y * I) * l)) ∧
    ∀ σ : ℝ, ∃ C, ∀ l : ℝ, ‖∫ y : ℝ, E (σ + y * I) * exp ((σ + y * I) * l)‖ ≤ C * Real.exp (σ * l) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hb 0 0
    refine continuous_of_dominated (bound := fun y => C * Real.exp (-y ^ 2 / 2)) (fun l => ?_) (fun l => ?_)
      (gI.const_mul C) ?_
    · have : Continuous fun y : ℝ => E (y * I) * exp (y * I * l) := by
        have := hd.continuous
        fun_prop
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      have := pt E 0 C hC y l
      simpa using this
    · refine Eventually.of_forall fun y => ?_
      fun_prop
  · intro σ l
    have h := hsh (fun s => E s * exp (s * l)) (by fun_prop) (fun a b => ?_) 0 σ
    · simpa using h
    · obtain ⟨C, hC⟩ := hb a b
      refine ⟨C * Real.exp ((|a| + |b|) * |l|), fun s h1 h2 => ?_⟩
      have h3 := hC s h1 h2
      have h4 : ‖exp (s * l)‖ ≤ Real.exp ((|a| + |b|) * |l|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have e : (s * l).re = s.re * l := by simp
        rw [e]
        have h5 : |s.re| ≤ |a| + |b| := by
          rw [abs_le]
          constructor
          · have := neg_abs_le a; have := abs_nonneg b; linarith
          · have := le_abs_self b; have := abs_nonneg a; linarith
        calc s.re * l ≤ |s.re * l| := le_abs_self _
          _ = |s.re| * |l| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      rw [norm_mul]
      calc ‖E s‖ * ‖exp (s * l)‖ ≤ (C * Real.exp (-s.im ^ 2 / 2)) * Real.exp ((|a| + |b|) * |l|) :=
            mul_le_mul h3 h4 (norm_nonneg _) (le_trans (norm_nonneg _) h3)
        _ = _ := by ring
  · intro σ
    obtain ⟨C, hC⟩ := hb σ σ
    refine ⟨C * ∫ y : ℝ, Real.exp (-y ^ 2 / 2), fun l => ?_⟩
    have h := norm_integral_le_of_norm_le (f := fun y : ℝ => E (σ + y * I) * exp ((σ + y * I) * l))
      (((gI.const_mul C).mul_const (Real.exp (σ * l)))) (Eventually.of_forall fun y => pt E σ C hC y l)
    rwa [integral_mul_const, integral_const_mul] at h

theorem mellin_kernel_integral_shift_line (hch : ModulusCharacterKernelRules) (hsh : St_sh) (𝕜 : Type) [RCLike 𝕜] (i : ℤ) (E : ℂ → ℂ) (hd : Differentiable ℂ E)
    (hb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) :
    IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => ch (i, 0) t * ∫ y : ℝ, E (y * I) * exp (y * I * Real.log (md t.val))) ∧
    ∀ (σ : ℝ) (t : 𝕜ˣ), ch (i, 0) t * ∫ y : ℝ, E (y * I) * exp (y * I * Real.log (md t.val)) =
      ch (i, 0) t * ∫ y : ℝ, E (σ + y * I) * exp ((σ + y * I) * Real.log (md t.val)) := by
  obtain ⟨hc, he, hn⟩ := core hsh E hd hb
  obtain ⟨-, hpos, hmc, hx, -⟩ := hch 𝕜
  have hp : ∀ t : 𝕜ˣ, 0 < md t.val := fun t => hpos _ t.ne_zero
  refine ⟨⟨?_, fun σ => ?_⟩, fun σ t => by rw [he σ]⟩
  · refine (hx (i, 0)).1.mul ?_
    have hl : Continuous fun t : 𝕜ˣ => Real.log (md t.val) :=
      (hmc.comp Units.continuous_val).log fun t => (hp t).ne'
    exact hc.comp hl
  · obtain ⟨C, hC⟩ := hn σ
    refine ⟨C, fun t => ?_⟩
    have h1 : ‖ch (i, 0) t‖ = 1 := by
      have := ((hx (i, 0)).2.2 t t).2.2.2.2.1
      simpa using this
    rw [norm_mul, h1, one_mul, he σ, Real.rpow_def_of_pos (hp t), mul_comm (Real.log _)]
    exact hC _

theorem main : ModulusCharacterKernelRules → GammaFactorsEntireGaussianDecay → St_sh → FactorKernelDecayContourShift := by
  intro hch heb hsh 𝕜 _ i
  obtain ⟨dL, dR, hb⟩ := heb 𝕜 {(i, 0)}
  have hb' := hb (by simp)
  have hL := mellin_kernel_integral_shift_line hch hsh 𝕜 i (GaussianGammaProductLeft 𝕜 {(i, 0)}) dL fun a b => (hb' a b).imp fun C h s h1 h2 => (h s h1 h2).1
  have hR := mellin_kernel_integral_shift_line hch hsh 𝕜 i (GaussianGammaProductRight 𝕜 {(i, 0)}) dR fun a b => (hb' a b).imp fun C h s h1 h2 => (h s h1 h2).2
  exact ⟨hL.1, hR.1, fun σ t => ⟨hL.2 σ t, hR.2 σ t⟩⟩

end GeneralLinearForms.Proofs₂.MellinKernelDecay
