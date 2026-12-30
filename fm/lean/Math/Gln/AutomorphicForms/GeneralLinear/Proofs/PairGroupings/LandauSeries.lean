import Gln.AutomorphicForms.GeneralLinear.Proofs.PairGroupings.TensorParameterBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingLogDerivSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

theorem main : NumberFieldPlaces.St_q1 → DirichletAnalysis.St_landau → EulerProductPoles.St_eul → EulerProductPoles.St_ps → CuspidalPairFactorData → CuspidalCoefficientSeries := by
  intro hq1 hLan hEul hPs hpf0 Θ hOk k _ _ S a ha
  have hq := (hq1 k).1
  have hA := hOk.api k
  have hca := hA.cj S a ha
  obtain ⟨H, u, m, ⟨_, hH, hE⟩, hPole, hnz⟩ := hpf0 Θ hOk k S a (cj a) ha hca
  obtain ⟨rfl, rfl⟩ := hPole.2 (fun v _ => rfl)
  obtain ⟨n, hsm⟩ := small Θ hA hPs S a (cj a) ha hca
  obtain ⟨C0, hC0⟩ := hEul k n
  obtain ⟨hE1, hE2⟩ := hC0 S _ _ hsm hE
  have conv : ∀ (x : ℝ) (p : PlaceExponentPair k), ((‖cf S a (cj a) p‖ * Qp p ^ (-x) : ℝ) : ℂ) =
      lw S (ps 1 fun v => ten (a v) (cj a v)) p * (Qp p : ℂ) ^ (-(x : ℂ)) := by
    intro x p
    rw [weighted_powerSum_tensor_eq_pairCoeff hPs, Complex.ofReal_mul, ← cf_cj_eq_ofReal_norm hq, Complex.ofReal_cpow (by linarith [one_lt_primePowerNorm₂ hq p])]
    simp
  have hs : ∀ x : ℝ, 1 < x → HasSum (fun p => ((‖cf S a (cj a) p‖ * Qp p ^ (-x) : ℝ) : ℂ)) (nl H 0 1 x) := by
    apply hLan (PlaceExponentPair k) Qp (fun p => ‖cf S a (cj a) p‖) (nl H 0 1) 1 (one_lt_primePowerNorm₂ hq) (fun p => norm_nonneg _)
    · intro x hx
      exact analyticAt_negLogDeriv H hH x (by simpa using hx) (hnz _ (by simpa using hx.le))
    · filter_upwards [eventually_gt_atTop 2] with x hx
      have h := (hE1 x (by simpa using hx)).2.2
      rw [neg_logDeriv_div_sub_one_eq H hH x (by simp; linarith) (hnz _ (by simp; linarith))] at h
      simpa only [conv] using h
  have cont : ContinuousOn (fun x : ℝ => logDeriv H x) (Icc 1 3) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ))
      (analyticAt_logDeriv_of_re_pos H hH x (by simp; linarith [hx.1]) (hnz _ (by simpa using hx.1))).continuousAt Complex.continuous_ofReal.continuousAt
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine ⟨max C0 C1, fun x hx => ?_⟩
  have hr := Complex.hasSum_re (hs x hx)
  simp only [ofReal_re] at hr
  refine ⟨hr.summable, ?_⟩
  rw [hr.tsum_eq]
  have hpos : 0 < 1 / (x - 1) := by
    have : 0 < x - 1 := by linarith
    positivity
  by_cases h3 : x ≤ 3
  · have e : nl H 0 1 x = ((1 / (x - 1) : ℝ) : ℂ) - logDeriv H x := by
      unfold nl; push_cast; simp
    rw [e, sub_re, ofReal_re]
    have h1 := hC1 x ⟨hx.le, h3⟩
    have h2 := abs_re_le_norm (logDeriv H x)
    have h4 := neg_abs_le ((logDeriv H x).re)
    have h5 := le_max_right C0 C1
    linarith
  · have h1 := (hE2 x (by simp; linarith)).1
    rw [← norm_neg, neg_logDeriv_div_sub_one_eq H hH x (by simp; linarith) (hnz _ (by simp; linarith))] at h1
    have h2 := abs_re_le_norm (nl H 0 1 x)
    have h4 := le_abs_self ((nl H 0 1 x).re)
    have h5 := le_max_left C0 C1
    linarith

end GeneralLinearForms.Proofs₂.PairGroupingLogDerivSeries
