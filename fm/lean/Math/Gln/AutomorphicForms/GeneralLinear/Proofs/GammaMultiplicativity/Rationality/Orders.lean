import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Rationality.PuncturedNonvanishing

open Complex Polynomial Filter Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalityOrders

theorem main : GeneralLinearForms.GammaMultiplicativity.EntireQuotientPeriodic → GeneralLinearForms.GammaMultiplicativity.PeriodicQuotientOrderShift → GeneralLinearForms.GammaMultiplicativity.ExistsPolynomialDominatingOrder → GeneralLinearForms.GammaMultiplicativity.ExistsDenominatorPolynomial := by
  intro hidp hordp hordQ q A B hR
  have hper := hidp q A B hR
  obtain ⟨hq, hA, hB, hA0, hB0, f, f', K, K', r, hr, hf, hf', h1, h2⟩ := hR
  have hq0 : 0 < q := by linarith
  have hord := hordp A B (GeneralLinearForms.GammaMultiplicativity.pd q) hA hB hper
  obtain ⟨r', hr', hr'r, hnz⟩ := nz' hq hr hB hB0 A K' hf' h2
  have hP : 0 < 2 * Real.pi / Real.log q := div_pos (by positivity) (Real.log_pos hq)
  set P := 2 * Real.pi / Real.log q with hPdef
  obtain ⟨Q, hQ0, hQ⟩ := hordQ q B (Set.Icc (Real.logb q r) (-Real.logb q r') ×ℂ Set.Icc 0 P) hq hB hB0
    (isCompact_Icc.reProdIm isCompact_Icc)
  refine ⟨Q, hQ0, fun s => ?_⟩
  have hg : Differentiable ℂ (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) := Q.differentiable.comp (dX hq)
  have hmul : analyticOrderAt (fun s => Q.eval ((q : ℂ) ^ (-s)) * A s) s =
      analyticOrderAt (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) s + analyticOrderAt A s :=
    analyticOrderAt_mul (hg.analyticAt s) (hA.analyticAt s)
  rw [hmul]
  by_cases c1 : ‖(q : ℂ) ^ s‖ < r
  · refine le_trans ?_ le_add_self
    have hev : ∀ᶠ t in 𝓝 s, ‖(q : ℂ) ^ t‖ < r :=
      ((differentiable_ofReal_cpow₂ hq).continuous.norm.continuousAt).eventually_lt continuousAt_const c1
    apply ord_le (u := fun t => f ((q : ℂ) ^ t)) (w := fun t => ((q : ℂ) ^ t) ^ K) (analyticAt_comp_of_norm_lt hf (differentiable_ofReal_cpow₂ hq) c1)
      (((differentiable_ofReal_cpow₂ hq).pow K).analyticAt s) (hA.analyticAt s) (hB.analyticAt s) (pow_ne_zero _ (ne0 hq _))
    filter_upwards [hev] with t ht using h1 t ht
  by_cases c2 : ‖(q : ℂ) ^ (-s)‖ < r'
  · refine le_trans ?_ le_add_self
    have c2' := c2.trans_le hr'r
    have hev : ∀ᶠ t in 𝓝 s, ‖(q : ℂ) ^ (-t)‖ < r :=
      ((dX hq).continuous.norm.continuousAt).eventually_lt continuousAt_const c2'
    apply ord_le (w := fun t => f' ((q : ℂ) ^ (-t))) (u := fun t => ((q : ℂ) ^ (-t)) ^ K') 
      (((dX hq).pow K').analyticAt s) (analyticAt_comp_of_norm_lt hf' (dX hq) c2') (hA.analyticAt s) (hB.analyticAt s) (hnz _ (ne0 hq _) c2)
    filter_upwards [hev] with t ht using (h2 t ht).symm
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hP s.im 0
  rw [norm_cpow_eq_rpow_re_of_pos hq0, not_lt, ← Real.logb_le_iff_le_rpow hq hr] at c1
  rw [norm_cpow_eq_rpow_re_of_pos hq0, not_lt, ← Real.logb_le_iff_le_rpow hq hr', neg_re] at c2
  have hre : (s + k * GeneralLinearForms.GammaMultiplicativity.pd q).re = s.re := by rw [period_eq_two_pi_div_log_mul_I]; simp
  have him : (s + k * GeneralLinearForms.GammaMultiplicativity.pd q).im = s.im + k • P := by rw [period_eq_two_pi_div_log_mul_I]; simp [hPdef]
  have hT : s + k * GeneralLinearForms.GammaMultiplicativity.pd q ∈ Set.Icc (Real.logb q r) (-Real.logb q r') ×ℂ Set.Icc 0 P := by
    rw [mem_reProdIm, hre, him]
    refine ⟨⟨c1, by linarith⟩, hk.1, ?_⟩
    have := hk.2
    rw [zero_add] at this
    exact this.le
  have hB1 := hQ _ hT
  have htr : analyticOrderAt (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) (s + k * GeneralLinearForms.GammaMultiplicativity.pd q) =
      analyticOrderAt (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) s := by
    have h3 := analyticOrderAt_comp_of_deriv_ne_zero (f := fun s : ℂ => Q.eval ((q : ℂ) ^ (-s)))
      (g := fun t : ℂ => t + k * GeneralLinearForms.GammaMultiplicativity.pd q) (z₀ := s)
      ((differentiable_id.add_const _).analyticAt s) (by simp)
    rw [← h3]
    congr 1
    funext t
    simp only [Function.comp, cpow_neg_add_int_mul_period hq]
  rw [htr] at hB1
  calc analyticOrderAt B s ≤ analyticOrderAt A (s + k * GeneralLinearForms.GammaMultiplicativity.pd q) + analyticOrderAt B s := le_add_self
    _ = analyticOrderAt A s + analyticOrderAt B (s + k * GeneralLinearForms.GammaMultiplicativity.pd q) := hord s k
    _ ≤ analyticOrderAt A s + analyticOrderAt (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) s := by gcongr
    _ = _ := add_comm _ _

end GeneralLinearForms.Proofs₂.RationalityOrders
