import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.SolutionAtInfinity.StepFunction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.SolutionAtInfinity.Exponential

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.SolutionAtInfinity
open Filter Topology
noncomputable section

theorem solution_at_infinity_of_logarithm : Log_Cut → Far_Cut := by
  intro hL E _ _ _ G _ _ φ m a g R ha hR haR
  set x : Fin m → ℝ := fun i : Fin m => (a i).re with hx
  set h : G := (List.ofFn fun i : Fin m => (g i)⁻¹).prod with hh
  obtain ⟨N, hN, C, hC⟩ := hL E (φ h⁻¹) (orderOf h⁻¹) (orderOf_pos _) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  obtain ⟨B, hB⟩ := (Set.finite_range fun y : G => ‖φ y‖).bddAbove
  have hB' : ∀ y : G, ‖φ y‖ ≤ B := fun y => hB ⟨y, rfl⟩
  refine ⟨fun u : ℂ => NormedSpace.exp (Complex.log (-u) • N) * φ (if u.im ≤ 0 then stp x g u.re else 1), 1, C * B,
    fun u hu => ⟨?_, (unit_exp _).mul ((Group.isUnit _).map φ), ?_⟩⟩
  · have hn : ∀ i : Fin m, ‖a i‖ < ‖u‖ := fun i => (haR i).trans hu
    have cre : Tendsto Complex.re (𝓝 u) (𝓝 u.re) := Complex.continuous_re.tendsto u
    have cim : Tendsto Complex.im (𝓝 u) (𝓝 u.im) := Complex.continuous_im.tendsto u
    rcases lt_trichotomy u.im 0 with hi | hi | hi
    · have hA := analyticAt_exp_smul N (analyticAt_log_neg (Or.inr hi.ne))
      have ev : ∀ᶠ z : ℂ in 𝓝 u, z.im < 0 := cim.eventually (gt_mem_nhds hi)
      by_cases hc : ∃ i : Fin m, u.re = (a i).re
      · obtain ⟨i, hc⟩ := hc
        have h2 : u.im < (a i).im := by
          have := im_lt (hn i) hc
          rw [abs_of_neg hi] at this
          linarith [neg_abs_le (a i).im]
        rw [jump_eq_of_mem_halfLine ha.injective g hc h2]
        unfold SecAt
        refine (hA.mul (analyticAt_const (v := φ (stp x g (x i))))).congr ?_
        have e := stp_eventually_jump_at ha g i
        have hc' : u.re = x i := hc
        rw [hc'] at cre ⊢
        filter_upwards [ev, cre.eventually e] with z hz hs
        simp only [Pi.mul_apply, if_pos hz.le]
        rw [← hs]
        split_ifs
        · rfl
        · rw [map_mul, mul_assoc]
      · rw [jump_eq_one_of_notMem_halfLines g (fun i hi => hc ⟨i, hi.1⟩), map_one, secAt_one]
        refine (hA.mul (analyticAt_const (v := φ (stp x g u.re)))).congr ?_
        filter_upwards [ev, cre.eventually (stp_eventually_eq_of_ne (x := x) g fun i e => hc ⟨i, e.symm⟩)] with z hz hs
        simp only [Pi.mul_apply, if_pos hz.le, hs]
    · have hne : ∀ i : Fin m, |(a i).re| < |u.re| := fun i => by
        have e : ‖u‖ = |u.re| := by
          rw [← Complex.abs_re_eq_norm.2 hi]
        exact (Complex.abs_re_le_norm _).trans_lt (e ▸ hn i)
      have hu0 : u.re ≠ 0 := fun e => by
        have : u = 0 := Complex.ext e hi
        rw [this, norm_zero] at hu
        exact lt_asymm hR hu
      have hoff : ∀ i : Fin m, x i ≠ u.re := fun i e => (hne i).ne (congrArg abs e)
      rw [jump_eq_one_of_notMem_halfLines g (fun i hi => hoff i hi.1.symm), map_one, secAt_one]
      have ev := cre.eventually (stp_eventually_eq_of_ne (x := x) g hoff)
      rcases hu0.lt_or_gt with hr | hr
      · have e1 : stp x g u.re = 1 := stp_eq_one_of_le g fun i => by
          have := hne i
          rw [abs_of_neg hr] at this
          have h3 := neg_abs_le (a i).re
          show u.re ≤ (a i).re
          linarith
        refine (analyticAt_exp_smul N (analyticAt_log_neg (Or.inl hr))).congr ?_
        filter_upwards [ev] with z hs
        rw [hs, e1, ite_self, map_one, mul_one]
      · have e1 : stp x g u.re = h := stp_eq_prod_inv_of_lt g fun i => by
          have := hne i
          rw [abs_of_pos hr] at this
          exact (le_abs_self _).trans_lt this
        have hl : AnalyticAt ℂ (fun z : ℂ => Complex.log z - Real.pi * Complex.I) u :=
          (analyticAt_clog (Or.inl hr)).sub analyticAt_const
        refine (analyticAt_exp_smul N hl).congr ?_
        filter_upwards [ev, cre.eventually (lt_mem_nhds hr)] with z hs hz
        rw [hs, e1]
        split_ifs with hc
        · rw [log_neg_down hz hc, exp_add_smul, hN, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
        · rw [log_neg_up (not_le.1 hc), map_one, mul_one]
    · have hj : ∀ i : Fin m, ¬ (u.re = (a i).re ∧ u.im < (a i).im) := fun i hc => by
        have := im_lt (hn i) hc.1
        rw [abs_of_pos hi] at this
        linarith [le_abs_self (a i).im, hc.2]
      rw [jump_eq_one_of_notMem_halfLines g hj, map_one, secAt_one]
      refine (analyticAt_exp_smul N (analyticAt_log_neg (Or.inr hi.ne'))).congr ?_
      filter_upwards [cim.eventually (lt_mem_nhds hi)] with z hz
      rw [if_neg (not_le.2 hz), map_one, mul_one]
  · have h1 := hC (Complex.log (-u))
    rw [Complex.log_re, norm_neg, Real.exp_log (hR.trans hu)] at h1
    calc _ ≤ _ := norm_mul_le _ _
      _ ≤ (C * (1 + ‖u‖)) * B := mul_le_mul h1 (hB' _) (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by ring

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.SolutionAtInfinity
