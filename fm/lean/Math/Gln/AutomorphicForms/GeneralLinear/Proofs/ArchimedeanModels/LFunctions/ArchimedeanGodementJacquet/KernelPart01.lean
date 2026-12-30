import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.EntireIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.ParameterContinuity

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetKernelCharacter
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation GeneralLinearForms.Proofs₂.MellinTransformFubini

theorem integrable_mul_iteratedDeriv {X : Type} [MeasurableSpace X] {lam : Measure X} {w : X → ℂ} {s₀ : ℂ} (m : ℕ) : ∀ (K : X → ℂ → ℂ) (g : X → ℝ) (r : ℝ), Hyp lam w K g s₀ r →
    Integrable (fun x => w x * iteratedDeriv m (K x) s₀) lam := by
  induction m with
  | zero => intro K g r h; simpa using h.int (s := s₀) (by simpa using h.r0.le)
  | succ m ih =>
    intro K g r h
    simpa only [iteratedDeriv_succ'] using ih _ _ _ h.der

theorem ch0 {𝕜 : Type} [RCLike 𝕜] (s : ℂ) (a : 𝕜ˣ) : ch (0, s) a = exp (s * Real.log (md a.val)) := by
  simp [ch]

theorem main : ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → MellinDerivativeUnderIntegral := by
  intro hu hch 𝕜 _ _ _ μ c m s₀ hμ hc
  have := hμ
  obtain ⟨hB, ν, hν, hk⟩ := hu 𝕜 μ hμ
  set L : 𝕜ˣ → ℝ := fun a => Real.log (md a.val) with hL
  have hLc : Continuous L := by
    refine Continuous.log ((hch 𝕜).2.2.1.comp Units.continuous_val) fun a => (md_pos a).ne'
  set K : 𝕜ˣ → ℂ → ℂ := fun a s => exp (-(L a : ℂ) * s) with hK
  have hKe : ∀ a s, (1 : ℂ) / ch (0, s) a = K a s := fun a s => by
    rw [ch0, one_div, ← Complex.exp_neg]; simp only [hK, hL]; congr 1; ring
  set g : 𝕜ˣ → ℝ := fun a => Real.exp (-(L a) * (s₀.re - 1)) + Real.exp (-(L a) * (s₀.re + 1)) with hg
  have hint : ∀ σ : ℝ, Integrable (fun a => ‖c a‖ * Real.exp (-(L a) * σ)) ν := fun σ => by
    have h := (kdI μ ν hk _ (((hch 𝕜).2.2.2.2.2.2.2 c hc).2.1 (0, (σ : ℂ)))).norm
    refine h.congr (Eventually.of_forall fun a => ?_)
    beta_reduce
    rw [div_eq_mul_one_div, hKe, norm_mul, Complex.norm_exp]
    simp [hK]
  have H : Hyp ν c K g s₀ 1 :=
    { d := fun a => (differentiable_id.const_mul _).cexp
      m := fun s => (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp hLc).neg).mul continuous_const)).aestronglyMeasurable
      wm := hc.1.aestronglyMeasurable
      b := fun a s hs => by
        simp only [hK, hg]
        rw [Complex.norm_exp]
        have e : (-(L a : ℂ) * s).re = -(L a) * s.re := by simp
        rw [e]
        have h1 : |s.re - s₀.re| ≤ 1 := by
          rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hs
        obtain ⟨h2, h3⟩ := abs_le.1 h1
        rcases le_total 0 (L a) with h | h
        · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
          nlinarith
        · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
          nlinarith
      i := by
        refine ((hint (s₀.re - 1)).add (hint (s₀.re + 1))).congr (Eventually.of_forall fun a => ?_)
        simp only [hg, Pi.add_apply]; ring
      r0 := one_pos }
  have hd : ∀ a, iteratedDeriv m (K a) s₀ = (-(Real.log (md a.val) : ℂ)) ^ m / ch (0, s₀) a := fun a => by
    rw [div_eq_mul_one_div, hKe]
    simp only [hK]
    rw [iteratedDeriv_cexp_const_mul]
  have e1 : (fun a => c a * ((-(Real.log (md a.val) : ℂ)) ^ m / ch (0, s₀) a)) = fun a => c a * iteratedDeriv m (K a) s₀ := by
    funext a; rw [hd]
  have e2 : (fun s => UnitsMellinTransform μ c (0, s)) = fun s => ∫ a, c a * K a s ∂ν := by
    funext s
    unfold UnitsMellinTransform
    rw [(hk _).2]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    beta_reduce
    rw [div_eq_mul_one_div, hKe]
  rw [e1, e2, (hk _).1, (hk _).2]
  exact ⟨integrable_mul_iteratedDeriv m K g 1 H, iteratedDeriv_integral₂ m K g 1 H⟩

end GeneralLinearForms.Proofs₂.GodementJacquetKernelCharacter
