import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.BoundedSupport
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Holomorphy.ExponentialIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogDetFactorBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → ShintaniWhittakerFormula → WhittakerSummandGaugeDominated → ConverseTheoremPreliminaries.St_L1 → RankinSelbergIntegralEntire := by
  intro K hC _ hG hL1 k _ _ _ _ J c S a l F Θ aw φ ws hi g hg
  obtain ⟨hGg, -, -⟩ := hG k J c S a l F Θ aw ws g (mem_centreMirabolicSet_of_mem_trivialOnSet hg)
  obtain ⟨B, hB⟩ := exists_abs_logNormDet_bound K hC ws g hg
  obtain ⟨σ₀, hσ⟩ := hL1 k (J + 1) _ hGg
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ, s₀.re - 1 / 2 = σ₀ := ⟨((σ₀ + 1 / 2 : ℝ) : ℂ), by simp⟩
  obtain ⟨hc0, hI0⟩ := integrable_mul_whittakerCoeff_mul_exp_logDet K hC c (RestrictedWhittakerTranslate c F g) hGg.1 φ hi s₀ (by rw [hs₀]; exact hσ σ₀ le_rfl _)
  have hW := (hC k _ (-c) φ _ φ.continuous hi 0 (Nat.zero_le _)).1
  have hlc := continuous_logDet₃ (k := k) (m := J + 1) K.ln
  set Gf : G k (J + 1) → ℂ := fun h => RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h * exp ((s₀ - 1 / 2) * lnd h) with hGf
  set τ : G k (J + 1) → ℝ := fun h => max (-(max B 0)) (min (max B 0) (lnd h)) with hτd
  have hτc : Continuous τ := continuous_const.max (continuous_const.min hlc)
  have hτ : ∀ h, |τ h| ≤ max B 0 := fun h => by
    have b0 : 0 ≤ max B 0 := le_max_right _ _
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have key : ∀ s, PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ S s = ∫ h, Gf h * exp ((s - s₀) * τ h) ∂((qm k (J + 1) 0).restrict {h | ∀ u ∉ S, NK u h}) := by
    intro s
    unfold PartialRankinSelbergIntegral
    have m1 : Measurable fun h => RestrictedWhittakerTranslate c F g h * co (-c) 0 φ h * exp ((s - 1 / 2) * lnd h) :=
      ((hGg.1.mul hW).mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc)))).measurable
    have m2 : Measurable fun h => Gf h * exp ((s - s₀) * τ h) :=
      (hc0.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hτc)))).measurable
    refine integral_congr_ae ((ae_restrict_iff (measurableSet_eq_fun m1 m2)).2 (ae_of_all _ fun h hD => ?_))
    by_cases hA : RestrictedWhittakerTranslate c F g h = 0
    · simp [hGf, hA]
    · have h1 := abs_le.1 ((hB h hD hA).trans (le_max_left B 0))
      have : τ h = lnd h := by
        rw [hτd]; simp only
        rw [min_eq_right h1.2, max_eq_right h1.1]
      rw [this]
      simp only [hGf]
      rw [mul_assoc _ (exp _) (exp _), ← Complex.exp_add]
      congr 2; ring
  have hd : Differentiable ℂ fun s : ℂ => ∫ h, Gf h * exp (s * τ h) ∂((qm k (J + 1) 0).restrict {h | ∀ u ∉ S, NK u h}) := by
    intro s
    have := (GeneralLinearForms.Proofs₂.L_b78.hol ((qm k (J + 1) 0).restrict {h | ∀ u ∉ S, NK u h}) Gf τ (|s.re| + 1) hc0.aestronglyMeasurable
      hτc.measurable ?_).1
    · exact (this s (by show |s.re| < |s.re| + 1; linarith)).differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).mem_nhds (by show |s.re| < |s.re| + 1; linarith))
    · calc _ ≤ ∫⁻ x, ‖Gf x‖ₑ * ENNReal.ofReal (Real.exp ((|s.re| + 1 + 1) * max B 0)) ∂((qm k (J + 1) 0).restrict {h | ∀ u ∉ S, NK u h}) := by
            refine lintegral_mono fun x => ?_
            have : (|s.re| + 1 + 1) * |τ x| ≤ (|s.re| + 1 + 1) * max B 0 := mul_le_mul_of_nonneg_left (hτ x) (by positivity)
            gcongr
        _ = (∫⁻ x, ‖Gf x‖ₑ ∂((qm k (J + 1) 0).restrict {h | ∀ u ∉ S, NK u h})) * ENNReal.ofReal (Real.exp ((|s.re| + 1 + 1) * max B 0)) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top (hI0.integrableOn (s := {h | ∀ u ∉ S, NK u h})).2 ENNReal.ofReal_lt_top
  have e : PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ S = (fun s : ℂ => ∫ h, Gf h * exp (s * τ h) ∂((qm k (J + 1) 0).restrict {h | ∀ u ∉ S, NK u h})) ∘
      fun s => s - s₀ := funext key
  rw [e]
  exact hd.comp (differentiable_id.sub_const _)

end GeneralLinearForms.Proofs₂.LogDetFactorBound
