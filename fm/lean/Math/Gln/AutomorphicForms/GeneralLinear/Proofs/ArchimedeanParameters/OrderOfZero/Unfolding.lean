import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.ZetaIntegralIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.Vanishing

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergColumnUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem main : St_van → PoleIndependentOfEntireQuotient → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → PoleAfterRemovingTestFunction := by
  intro van polU eb _ 𝕜 _ _ _ μ hSD n r hr ν hν T e W W' σ E Φ s₁ p F hW hW' hΦ1 hΦ2 hP
  have := hSD.1
  have := hν.1
  let Φs : 𝓢(Fin r → 𝕜, ℂ) := (hΦ2.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hΦ1)
  obtain ⟨φ, -, hφ⟩ := GeneralLinearForms.Proofs₂.ArchimedeanFourierInversion.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜 μ hSD (Fin r) Φs
  have hc : Continuous fun y : Fin r → 𝕜 => (RankinSelbergDefinitions.col r (-y) : GL (Fin n) 𝕜) := (GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.cont_col (A := 𝕜) (n := n) (l := r)).comp continuous_neg
  obtain ⟨K, hK⟩ : ∃ K : (Fin r → 𝕜) → ℂ → ℂ, K = fun y s => E (RankinSelbergDefinitions.col r (-y)) 1 s := ⟨_, rfl⟩
  have Kd : ∀ y, Differentiable ℂ (K y) := fun y => by rw [hK]; exact (F.bs _ _).1
  have Km : Measurable fun q : (Fin r → 𝕜) × ℂ => K q.1 q.2 := by
    rw [hK]
    exact (F.cont.comp ((hc.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))).measurable
  have Kb : ∀ s₀ : ℂ, ∃ (C : ℝ) (M : ℕ), ∀ y s, ‖s - s₀‖ ≤ 1 → ‖K y s‖ ≤ C * (1 + ‖y‖) ^ M := by
    intro s₀
    obtain ⟨C, M, h⟩ := F.grow (s₀.re - 1) (s₀.re + 1) 1
    refine ⟨C, M, fun y s hs => ?_⟩
    have h1 := abs_le.1 ((abs_re_le_norm (s - s₀)).trans hs)
    rw [sub_re] at h1
    rw [hK]
    exact h (RankinSelbergDefinitions.col r (-y)) 1 s (1 + ‖y‖) (by linarith [norm_nonneg y]) (by simpa using entryBound_col (n := n) (-y)) entryBound_one (by linarith [h1.1]) (by linarith [h1.2])
  have Ki : ∀ (C : ℝ) (M : ℕ), Integrable (fun y => ‖φ y‖ * (C * (1 + ‖y‖) ^ M)) (Measure.pi fun _ : Fin r => μ) := fun C M => by
    refine ((schwartz_integrable_norm_mul_one_add_pow μ φ M).const_mul C).congr (Eventually.of_forall fun y => ?_)
    simp only; ring
  have KE : ∀ y (s : ℂ), σ < s.re → ze μ ν hr.le (fun g => W (g * RankinSelbergDefinitions.col r (-y))) W' s * GaussianGammaProductLeft 𝕜 T s = K y s := fun y s hs => by
    have := F.eqR (RankinSelbergDefinitions.col r (-y)) 1 s hs
    simp only [mul_one] at this
    rw [hK]; exact this
  have Hd : Differentiable ℂ fun s => ∫ y, φ y * K y s ∂(Measure.pi fun _ : Fin r => μ) := fun s₀ => by
    obtain ⟨C, M, h⟩ := Kb s₀
    exact (GeneralLinearForms.Proofs₂.OrderOfZeroVanishing.hd φ.continuous.measurable ⟨one_pos, Kd, Km, h, Ki C M⟩ s₀ (Metric.mem_ball_self (by norm_num))).differentiableAt
  have HE : ∀ s : ℂ, σ < s.re → zetaWithLastRowTest μ ν hr.le W W' (fun y => Φ y) s * GaussianGammaProductLeft 𝕜 T s = ∫ y, φ y * K y s ∂(Measure.pi fun _ : Fin r => μ) := by
    intro s hs
    obtain ⟨G, M, hG, hb⟩ := F.majorantRight 1 s hs
    rw [ident μ ν hν.2.1 hr W W' hW hW' s φ (fun y => Φ y) hφ G M hG (fun y p hp => by
      have := hb (RankinSelbergDefinitions.col r (-y)) 1 (1 + ‖y‖) (by linarith [norm_nonneg y]) (by simpa using entryBound_col (n := n) (-y)) entryBound_one p hp
      simp only [mul_one] at this
      exact this), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [mul_assoc, KE y s hs]
  have hEL : analyticOrderAt (GaussianGammaProductLeft 𝕜 T) s₁ ≠ ⊤ := by
    obtain ⟨s0, h0⟩ := GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep.exists_EL_ne_zero (𝕜 := 𝕜) T
    exact GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep.ord_ne_top _ (eb 𝕜 T).1 s0 h0 s₁
  obtain ⟨o1, o2⟩ := polU _ s₁ p σ (GaussianGammaProductLeft 𝕜 T) _ hP (eb 𝕜 T).1 Hd HE hEL
  by_contra hno
  push Not at hno
  have key : ∀ y, analyticOrderAt (K y) s₁ = ⊤ ∨ analyticOrderAt (GaussianGammaProductLeft 𝕜 T) s₁ < analyticOrderAt (K y) s₁ + p := by
    intro y
    by_contra h
    push Not at h
    exact hno (-y) ⟨σ, GaussianGammaProductLeft 𝕜 T, K y, (eb 𝕜 T).1, Kd y, KE y, h.1, h.2⟩
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hEL
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 o1
  obtain ⟨C, M, hCM⟩ := Kb s₁
  rw [← hd, ← ha] at o2
  have o3 : a + p ≤ d := by exact_mod_cast o2
  have hv := van (Fin r → 𝕜) (Measure.pi fun _ : Fin r => μ) φ K (fun y => C * (1 + ‖y‖) ^ M) s₁ (d - p) Kd Km φ.continuous.measurable hCM (Ki C M) (fun y => by
    rcases key y with h | h
    · rw [h]; exact ENat.natCast_lt_top _
    · rw [← hd] at h
      generalize analyticOrderAt (K y) s₁ = b at h ⊢
      induction b using ENat.recTopCoe with
      | top => exact ENat.natCast_lt_top _
      | coe b => norm_cast at h ⊢; omega)
  rw [← ha] at hv
  norm_cast at hv
  omega

end GeneralLinearForms.Proofs₂.RankinSelbergColumnUnfolding
