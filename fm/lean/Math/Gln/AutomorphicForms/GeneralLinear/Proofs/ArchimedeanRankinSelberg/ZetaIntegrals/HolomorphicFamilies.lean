import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightMeasurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EntryBoundMonotonicity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma entryBound_mono₃ {C C' : ℝ} (h : C ≤ C') {g : GL (Fin n) 𝕜} (hg : HasEntriesBoundedBy C g) : HasEntriesBoundedBy C' g := fun a b => ⟨(hg a b).1.trans h, (hg a b).2.trans h⟩

theorem pack (hint : JacquetFunctionals.St_hint) {Q : Type} [MeasurableSpace Q] (m : Measure Q) (good : Q → Prop) (hgm : MeasurableSet {q | good q}) (hga : ∀ᵐ q ∂m, good q)
    (T : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 → ℂ → Q → ℂ) (hm : ∀ p s, Measurable (T p s)) (hd : ∀ p q, Differentiable ℂ fun s => T p s q) (hc : ∀ s q, Continuous fun p => T p s q)
    (hu : ∀ s s' : ℂ, s.re = s'.re → ∀ q, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ p, T p s q = u * T p s' q) (adm : ℝ → ℝ → Prop)
    (hb : ∀ R a b : ℝ, adm a b → ∃ (G : Q → ℝ) (M : ℕ), Integrable G m ∧ ∀ (p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜) (B : ℝ) (s : ℂ), 1 ≤ B → HasEntriesBoundedBy B p.1 → HasEntriesBoundedBy R p.2 → a ≤ s.re → s.re ≤ b → ∀ q, good q → ‖T p s q‖ ≤ B ^ M * G q) :
    (∀ p (s : ℂ), adm s.re s.re → Integrable (T p s) m) ∧
    (∀ p (s₀ : ℂ) (ε : ℝ), 0 < ε → adm (s₀.re - ε) (s₀.re + ε) → DifferentiableAt ℂ (fun s => ∫ q, T p s q ∂m) s₀) ∧
    (∀ a b R : ℝ, adm a b → ∃ C, ∀ p (s : ℂ), HasEntriesBoundedBy R p.1 → HasEntriesBoundedBy R p.2 → a ≤ s.re → s.re ≤ b → ‖∫ q, T p s q ∂m‖ ≤ C) ∧
    ∀ (a : ℝ) p₀, adm a a → ∀ δ > 0, ∀ᶠ p in 𝓝 p₀, ∀ s : ℂ, s.re = a → ‖∫ q, T p s q ∂m - ∫ q, T p₀ s q ∂m‖ ≤ δ := by
  have P1 : ∀ p (s : ℂ), adm s.re s.re → Integrable (T p s) m := fun p s ha => by
    obtain ⟨G, M, hG, h⟩ := hb (ArchimedeanParameters.bn p.2) _ _ ha
    exact (hG.const_mul (ArchimedeanParameters.bn p.1 ^ M)).mono' (hm p s).aestronglyMeasurable (hga.mono fun q hq => h p _ s (groupNorm_ge_one _) (Bn_bn_self _) (Bn_bn_self _) le_rfl le_rfl q hq)
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro p s₀ ε hε ha
    obtain ⟨G, M, hG, h⟩ := hb (ArchimedeanParameters.bn p.2) _ _ ha
    have d := hint Q m (fun q s => if good q then T p s q else 0) (fun q => ‖ArchimedeanParameters.bn p.1 ^ M * G q‖) s₀ ε hε (hG.const_mul _).norm
      (fun s _ => (Measurable.ite hgm (hm p s) measurable_const).aestronglyMeasurable)
      (fun q => by
        by_cases hq : good q
        · simp only [if_pos hq]; exact (hd p q).differentiableOn
        · simp only [if_neg hq]; exact differentiableOn_const _)
      (fun q s hs => by
        by_cases hq : good q
        · simp only [if_pos hq]
          have h1 : |(s - s₀).re| < ε := (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hs)
          rw [sub_re, abs_lt] at h1
          exact (h p _ s (groupNorm_ge_one _) (Bn_bn_self _) (Bn_bn_self _) (by linarith) (by linarith) q hq).trans (le_abs_self _)
        · simp only [if_neg hq, norm_zero]; exact norm_nonneg _)
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact integral_congr_ae (hga.mono fun q hq => by simp only [if_pos hq])
  · intro a b R ha
    obtain ⟨G, M, hG, h⟩ := hb R _ _ ha
    refine ⟨∫ q, max R 1 ^ M * G q ∂m, fun p s h1 h2 h3 h4 => ?_⟩
    exact norm_integral_le_of_norm_le (hG.const_mul _) (hga.mono fun q hq => h p _ s (le_max_right _ _) (entryBound_mono₃ (le_max_left _ _) h1) h2 h3 h4 q hq)
  · intro a p₀ ha δ hδ
    have := RightTriangularIntegral.sc (𝕜 := 𝕜) (n := r)
    have := RightTriangularIntegral.sc (𝕜 := 𝕜) (n := n)
    set R : ℝ := ArchimedeanParameters.bn p₀.1 + ArchimedeanParameters.bn p₀.2 + 1
    have hR1 : 1 ≤ R := by have := groupNorm_ge_one p₀.1; have := groupNorm_ge_one p₀.2; simp only [R]; linarith
    obtain ⟨G, M, hG, h⟩ := hb R _ _ ha
    have e1 : ∀ᶠ p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 in 𝓝 p₀, ArchimedeanParameters.bn p.1 < R :=
      (groupNorm_continuous.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (by have := groupNorm_ge_one p₀.2; simp only [R, Function.comp]; linarith)
    have e2 : ∀ᶠ p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 in 𝓝 p₀, ArchimedeanParameters.bn p.2 < R :=
      (groupNorm_continuous.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by have := groupNorm_ge_one p₀.1; simp only [R, Function.comp]; linarith)
    have hbd : ∀ p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜, ArchimedeanParameters.bn p.1 < R → ArchimedeanParameters.bn p.2 < R → ∀ q, good q → ‖T p a q‖ ≤ R ^ M * G q := fun p h1 h2 q hq =>
      h p R a hR1 (entryBound_mono₃ h1.le (Bn_bn_self _)) (entryBound_mono₃ h2.le (Bn_bn_self _)) (by simp) (by simp) q hq
    have lim : Tendsto (fun p => ∫ q, ‖T p a q - T p₀ a q‖ ∂m) (𝓝 p₀) (𝓝 (∫ _, (0 : ℝ) ∂m)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun q => 2 * (R ^ M * G q)) (Eventually.of_forall fun p => ((hm p a).sub (hm p₀ a)).norm.aestronglyMeasurable) ?_
        ((hG.const_mul _).const_mul _) (Eventually.of_forall fun q => ?_)
      · filter_upwards [e1, e2] with p h1 h2
        filter_upwards [hga] with q hq
        rw [norm_norm]
        have := hbd p h1 h2 q hq
        have := hbd p₀ e1.self_of_nhds e2.self_of_nhds q hq
        have := norm_sub_le (T p a q) (T p₀ a q)
        linarith
      · have : Tendsto (fun p => ‖T p a q - T p₀ a q‖) (𝓝 p₀) (𝓝 ‖T p₀ a q - T p₀ a q‖) := (((hc a q).sub continuous_const).norm).tendsto p₀
        simpa using this
    rw [integral_zero] at lim
    filter_upwards [lim.eventually_lt_const hδ] with p hp s hs
    have ha' : adm s.re s.re := by rw [hs]; exact ha
    rw [← integral_sub (P1 p s ha') (P1 p₀ s ha')]
    refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) hp.le)
    congr 1
    funext q
    obtain ⟨u, hu1, hu2⟩ := hu s a (by simp [hs]) q
    rw [hu2 p, hu2 p₀, ← mul_sub, norm_mul, hu1, one_mul]

end GeneralLinearForms.Proofs₂.EntryBoundMonotonicity
