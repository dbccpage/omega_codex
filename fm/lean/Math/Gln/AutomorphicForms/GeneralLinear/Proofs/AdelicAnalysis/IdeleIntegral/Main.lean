import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.IdeleIntegral.Orders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : NumberFieldPlaces.St_q1 → St_bas → AllIdeleLogNormProperties → IdelesWithGivenOrders → FinitePlacesEulerSumConverges → ArchimedeanDecayIntegralFinite → St_z1 := by
  intro hq1 hbas hln hz1t hz1f hz1i k _ _ _ σ hσ
  have hb := hbas k
  have hl := hln k
  have hq : ∀ v : Pl k, 2 ≤ q v := (hq1 k).1
  have hqpos : ∀ v : Pl k, 0 < q v := fun v => by linarith [hq v]
  obtain ⟨t, ht⟩ := hz1t k
  have htn : ∀ n v, ‖pv v (t n).val‖ = q v ^ (-n v) := fun n v => (ht n).2 v
  obtain ⟨N, hN⟩ := hz1i k σ (by linarith)
  refine ⟨N, fun M => ?_⟩
  obtain ⟨μ, hμ⟩ := ord hb hq M
  have hs := hz1f k σ hσ (-μ)
  have hcv : Continuous fun a : (Ad k)ˣ => a.val := Units.continuous_val
  have hH0 : MeasurableSet (H0 k) := by
    have e : H0 k = ⋂ v, {a : (Ad k)ˣ | ‖pv v a.val‖ = 1} := by ext a; simp [H0]
    rw [e]
    exact (isClosed_iInter fun v => isClosed_eq (continuous_norm.comp ((hb.cont.2.2 v).1.comp hcv))
      continuous_const).measurableSet
  have hI : MeasurableSet {a : (Ad k)ˣ | IsIntegralAdele₂ (M.val * a.val)} := by
    have e : {a : (Ad k)ˣ | IsIntegralAdele₂ (M.val * a.val)} = ⋂ v, {a : (Ad k)ˣ | ‖pv v (M.val * a.val)‖ ≤ 1} := by
      ext a; simp [IsIntegralAdele₂]
    rw [e]
    exact (isClosed_iInter fun v => isClosed_le (continuous_norm.comp ((hb.cont.2.2 v).1.comp
      (continuous_const.mul hcv))) continuous_const).measurableSet
  let f : (Ad k)ˣ → ℝ≥0∞ := fun a => ENNReal.ofReal (gz N M a.val * Real.exp (σ * ln a))
  have hfm : Measurable f := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · have e : (fun a : (Ad k)ˣ => gz N M a.val) =
          fun a => if IsIntegralAdele₂ (M.val * a.val) then ((1 + ‖pinf a.val‖) ^ N)⁻¹ else 0 := by
        funext a; rfl
      rw [e]
      exact Measurable.ite hI ((continuous_const.add (continuous_norm.comp (hb.cont.1.comp hcv))).pow N).measurable.inv
        measurable_const
    · exact (Real.continuous_exp.comp (continuous_const.mul hl.cont)).measurable
  let Φ : (Ad k)ˣ → ℝ≥0∞ :=
    (H0 k).indicator fun h => ENNReal.ofReal (((1 + ‖pinf h.val‖) ^ N)⁻¹ * Real.exp (σ * ln h))
  let S : (Pl k →₀ ℤ) → ℝ := fun n => n.sum fun v j => (j : ℝ) * Real.log (q v)
  let c : (Pl k →₀ ℤ) → ℝ := fun n => if ∀ v, (-μ) v ≤ n v then Real.exp (-σ * S n) else 0
  let G : (Pl k →₀ ℤ) → (Ad k)ˣ → ℝ≥0∞ := fun n => (H0 k).indicator fun h => f (t n * h)
  have hGm : ∀ n, Measurable (G n) := fun n => (hfm.comp (measurable_const_mul _)).indicator hH0
  have hcov : ∀ a, f a ≤ ∑' n, G n ((t n)⁻¹ * a) := by
    intro a
    obtain ⟨ν, hν⟩ := ord hb hq a
    have hmem : (t ν)⁻¹ * a ∈ H0 k := by
      simp only [H0, Set.mem_ofPred_eq]
      intro v
      rw [Units.val_mul, map_mul, norm_mul, nrm_inv, htn, hν, inv_mul_cancel₀ (zpow_ne_zero _ (hqpos v).ne')]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ν)
    simp only [G, Set.indicator_of_mem hmem, mul_inv_cancel_left]
  have hbound : ∀ n h, G n h ≤ ENNReal.ofReal (c n) * Φ h := by
    intro n h
    by_cases hh : h ∈ H0 k
    · simp only [G, Φ, Set.indicator_of_mem hh, f]
      have hh' : ∀ v, ‖pv v h.val‖ = 1 := hh
      have hpinf : pinf (t n * h).val = pinf h.val := by rw [Units.val_mul, map_mul, (ht n).1, one_mul]
      have hlt : ln (t n * h) = -S n + ln h := by
        rw [hl.mul, hl.fin (t n) n.support (ht n).1
          (fun v hv => by rw [htn, Finsupp.notMem_support_iff.1 hv, neg_zero, zpow_zero])]
        simp only [S, Finsupp.sum, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [htn, Real.log_zpow]; push_cast; ring
      by_cases hI' : IsIntegralAdele₂ (M.val * (t n * h).val)
      · have hmv : ∀ v, (-μ) v ≤ n v := by
          intro v
          have h1 := hI' v
          rw [Units.val_mul, map_mul, map_mul, norm_mul, norm_mul, hμ, htn, hh', mul_one,
            ← zpow_add₀ (hqpos v).ne'] at h1
          have h2 := (zpow_le_one_iff_right₀ (by linarith [hq v] : (1:ℝ) < q v)).1 h1
          simp only [Finsupp.coe_neg, Pi.neg_apply]; omega
        have hcn : c n = Real.exp (-σ * S n) := by simp only [c, if_pos hmv]
        rw [hcn, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply le_of_eq
        congr 1
        simp only [gz, if_pos hI', hpinf, hlt]
        have e : ∀ x y : ℝ, σ * (-x + y) = -σ * x + σ * y := fun x y => by ring
        rw [e, Real.exp_add]; ring
      · simp only [gz, if_neg hI', zero_mul, ENNReal.ofReal_zero]; exact bot_le
    · simp only [G, Φ, Set.indicator_of_notMem hh]; exact bot_le
  have hstep : ∀ n, ∫⁻ a, G n ((t n)⁻¹ * a) ∂Measure.haar ≤ ENNReal.ofReal (c n) * ∫⁻ h, Φ h ∂Measure.haar := by
    intro n
    rw [lintegral_mul_left_eq_self (G n) (t n)⁻¹, ← lintegral_const_mul' (ENNReal.ofReal (c n)) Φ ENNReal.ofReal_ne_top]
    exact lintegral_mono (hbound n)
  have hΦint : ∫⁻ h, Φ h ∂Measure.haar < ⊤ := by
    erw [lintegral_indicator hH0]; exact hN
  have hcs : ∑' n, ENNReal.ofReal (c n) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by show 0 ≤ ite _ _ _; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]) hs]
    exact ENNReal.ofReal_ne_top
  calc ∫⁻ a, f a ∂Measure.haar
      ≤ ∫⁻ a, ∑' n, G n ((t n)⁻¹ * a) ∂Measure.haar := lintegral_mono hcov
    _ = ∑' n, ∫⁻ a, G n ((t n)⁻¹ * a) ∂Measure.haar :=
        lintegral_tsum fun n => ((hGm n).comp (measurable_const_mul _)).aemeasurable
    _ ≤ ∑' n, ENNReal.ofReal (c n) * ∫⁻ h, Φ h ∂Measure.haar := ENNReal.tsum_le_tsum hstep
    _ = (∑' n, ENNReal.ofReal (c n)) * ∫⁻ h, Φ h ∂Measure.haar := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hcs) hΦint

end GeneralLinearForms.Proofs₂.IdeleIntegralConvergence
