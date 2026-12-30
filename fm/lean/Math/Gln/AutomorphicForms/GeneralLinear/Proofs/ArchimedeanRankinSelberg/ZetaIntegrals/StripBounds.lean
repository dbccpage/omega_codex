import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaContinuationContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem idt (U : Set ℂ) (hU : IsOpen U) (hc : Convex ℝ U) (F G : ℂ → ℂ) (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U)
    (V : Set ℂ) (hV : IsOpen V) (z₀ : ℂ) (h0 : z₀ ∈ U) (h0' : z₀ ∈ V) (h : ∀ s ∈ V, F s = G s) : ∀ s ∈ U, F s = G s := by
  have := (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hU) hc.isPreconnected h0
    (Filter.eventually_of_mem (hV.mem_nhds h0') h)
  exact fun s hs => this hs

theorem idR (F G : ℂ → ℂ) (σ σ' : ℝ) (hF : DifferentiableOn ℂ F {s | σ < s.re}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, σ' < s.re → F s = G s) : ∀ s : ℂ, σ < s.re → F s = G s := by
  refine idt {s | σ < s.re} (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt σ) F G hF hG.differentiableOn
    {s | σ' < s.re} (isOpen_lt continuous_const continuous_re) ((max σ σ' + 1 : ℝ) : ℂ) ?_ ?_ h
  · simp only [Set.mem_ofPred_eq, ofReal_re]; linarith [le_max_left σ σ']
  · simp only [Set.mem_ofPred_eq, ofReal_re]; linarith [le_max_right σ σ']

theorem idL (F G : ℂ → ℂ) (σ σ' : ℝ) (hF : DifferentiableOn ℂ F {s | s.re < σ}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, s.re < σ' → F s = G s) : ∀ s : ℂ, s.re < σ → F s = G s := by
  refine idt {s | s.re < σ} (isOpen_lt continuous_re continuous_const) (convex_halfSpace_re_lt σ) F G hF hG.differentiableOn
    {s | s.re < σ'} (isOpen_lt continuous_re continuous_const) ((min σ σ' - 1 : ℝ) : ℂ) ?_ ?_ h
  · simp only [Set.mem_ofPred_eq, ofReal_re]; linarith [min_le_left σ σ']
  · simp only [Set.mem_ofPred_eq, ofReal_re]; linarith [min_le_right σ σ']

theorem boundedInStrips_sub {E E' : ℂ → ℂ} (h : IsEntireBoundedInStrips E) (h' : IsEntireBoundedInStrips E') : IsEntireBoundedInStrips fun s => E s - E' s := by
  refine ⟨h.1.sub h'.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.2 a b
  obtain ⟨C', hC'⟩ := h'.2 a b
  exact ⟨C + C', fun s h1 h2 => (norm_sub_le _ _).trans (add_le_add (hC s h1 h2) (hC' s h1 h2))⟩

theorem jc (hpl : ArchimedeanWhittakerIntegrals.PhragmenLindelofStrip₂) {Y : Type} [TopologicalSpace Y] (E : Y → ℂ → ℂ) (hBS : ∀ p, IsEntireBoundedInStrips (E p)) (σ : ℝ)
    (h : ∀ p₀, ∀ a : ℝ, σ < a → ∀ ε > 0, ∀ᶠ p in 𝓝 p₀, ∀ s : ℂ, (s.re = -a ∨ s.re = a) → ‖E p s - E p₀ s‖ ≤ ε) :
    Continuous fun q : Y × ℂ => E q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, s₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set a : ℝ := max |σ| |s₀.re| + 1 with ha
  have ha1 : σ < a := by linarith [le_max_left |σ| |s₀.re|, le_abs_self σ]
  have ha2 : |s₀.re| < a := by linarith [le_max_right |σ| |s₀.re|]
  have ha0 : 0 ≤ a := by linarith [abs_nonneg s₀.re]
  have e1 := h p₀ a ha1 (ε / 2) (half_pos hε)
  have e2 : ∀ᶠ s in 𝓝 s₀, ‖E p₀ s - E p₀ s₀‖ < ε / 2 := by
    have := (hBS p₀).1.continuous.continuousAt (x := s₀)
    rw [ContinuousAt, Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this (ε / 2) (half_pos hε)
  have e3 : ∀ᶠ s : ℂ in 𝓝 s₀, |s.re| < a :=
    (continuous_abs.comp continuous_re).continuousAt.eventually_lt continuousAt_const ha2
  rw [nhds_prod_eq]
  filter_upwards [e1.prod_mk (e2.and e3)] with q hq
  obtain ⟨h1, h2, h3⟩ := hq
  have := hpl (fun s => E q.1 s - E p₀ s) (-a) a (ε / 2) (boundedInStrips_sub (hBS _) (hBS _)) (by linarith) h1 q.2
    (by linarith [(abs_lt.1 h3).1]) (by linarith [(abs_lt.1 h3).2])
  rw [dist_eq_norm]
  calc ‖E q.1 q.2 - E p₀ s₀‖ = ‖(E q.1 q.2 - E p₀ q.2) + (E p₀ q.2 - E p₀ s₀)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt this h2
    _ = ε := by ring

theorem eb' (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry) (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖GaussianGammaProductLeft 𝕜 L s‖ ≤ C ∧ ‖GaussianGammaProductRight 𝕜 L s‖ ≤ C := by
  by_cases hL : L = 0
  · subst hL
    exact ⟨1, zero_le_one, fun s _ _ => by simp [GaussianGammaProductLeft, GaussianGammaProductRight]⟩
  · obtain ⟨C, hC⟩ := (heb 𝕜 L).2.2 hL a b
    refine ⟨|C|, abs_nonneg _, fun s h1 h2 => ?_⟩
    have e : C * Real.exp (-s.im ^ 2 / 2) ≤ |C| := by
      have h0 : Real.exp (-s.im ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s.im])
      calc C * Real.exp (-s.im ^ 2 / 2) ≤ |C| * Real.exp (-s.im ^ 2 / 2) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _ = |C| := mul_one _
    exact ⟨(hC s h1 h2).1.trans e, (hC s h1 h2).2.trans e⟩

end GeneralLinearForms.Proofs₂.ZetaContinuationContinuity
