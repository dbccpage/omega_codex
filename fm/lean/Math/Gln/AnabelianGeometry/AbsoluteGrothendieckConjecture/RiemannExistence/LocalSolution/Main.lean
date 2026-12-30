import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.LocalSolution.LogarithmBranch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.ExponentialGroup.BoundedHolomorphic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.Lo
open Complex Filter Topology

theorem analyticAt_exp_smul_of_analyticAt {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] (N : E) {f : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f u) : AnalyticAt ℂ (fun z : ℂ => NormedSpace.exp (f z • N)) u :=
  (NormedSpace.exp_analytic (𝕂 := ℂ) (f u • N)).comp_of_eq (hf.smul analyticAt_const) rfl

theorem lo_sec {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] {P N : E} {a u : ℂ} {al : ℝ}
    (hP : NormedSpace.exp ((2 * (Real.pi : ℂ) * I) • N) = P) (h : al < u.re) (h1 : u.re = a.re)
    (h2 : u.im < a.im) : SecAt P (fun z : ℂ => NormedSpace.exp (la a al z • N)) u := by
  have hpos : ∀ z : ℂ, z.im < a.im → 0 < (I * (z - a)).re := fun z hz => by simpa using hz
  have him : ∀ z : ℂ, (I * (z - a)).im = z.re - u.re := fun z => by simp [h1]
  have hf : AnalyticAt ℂ
      (fun z : ℂ => log (I * (z - a)) + Real.pi * I - log (z - ((al - 1 : ℝ) : ℂ))) u :=
    ((AnalyticAt.clog (f := fun z : ℂ => I * (z - a)) (x := u) (by fun_prop)
      (Or.inl (hpos u h2))).add analyticAt_const).sub (analyticAt_log_sub_ofReal h)
  refine (analyticAt_exp_smul_of_analyticAt N hf).congr ?_
  have hev : ∀ᶠ z in 𝓝 u, z.im < a.im := continuous_im.continuousAt.eventually (gt_mem_nhds h2)
  filter_upwards [hev] with z hz
  split_ifs with hc
  · rw [la, lo_log_left (hpos z hz) (by rw [him]; linarith)]
  · rw [la, lo_log_right (by rw [him]; linarith), ← hP,
      ← BanachHolomorphicSplitting.ExponentialGroup.exp_add_of_commute_banachAlgebra (((Commute.refl N).smul_left _).smul_right _), ← add_smul]
    congr 2
    ring

theorem lo_loc : Loc_Cut := by
  intro E _ _ _ P N a al hL hal
  obtain ⟨hP, C, hC⟩ := hL
  refine ⟨fun z : ℂ => NormedSpace.exp (la a al z • N), fun u h hu => ⟨fun h1 h2 => lo_sec hP h h1 h2,
    fun hc => analyticAt_exp_smul_of_analyticAt N (analyticAt_logarithmBranch h hu hc)⟩, fun u => BanachHolomorphicSplitting.ExponentialGroup.isUnit_exp_banachAlgebra _, ?_, ?_⟩
  · refine ⟨|C| * (1 + Real.exp ‖a - ((al - 1 : ℝ) : ℂ)‖), ?_⟩
    have hev : ∀ᶠ z in 𝓝 a, al < z.re := continuous_re.continuousAt.eventually (lt_mem_nhds hal)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with z hz hza
    refine (hC _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    have := Real.exp_le_exp.2 (lo_re_le (a := a) hz hza)
    linarith
  · intro s t hs hst
    obtain ⟨δ, hδ, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ BanachHolomorphicSplitting.OpenVerticalStrip s t, δ ≤ |u.re - a.re| := by
      rcases hst with h | h
      · exact ⟨a.re - t, by linarith, fun u hu => le_abs.2 (Or.inr (by linarith [hu.2]))⟩
      · exact ⟨s - a.re, by linarith, fun u hu => le_abs.2 (Or.inl (by linarith [hu.1]))⟩
    have hne : ∀ u ∈ BanachHolomorphicSplitting.OpenVerticalStrip s t, u.re ≠ a.re := fun u hu e => by
      have := hd u hu
      rw [e, sub_self, abs_zero] at this
      linarith
    refine ⟨[fun z : ℂ => la a al z • N], ?_, fun u _ => by simp⟩
    intro F hF
    rw [List.mem_singleton.1 hF]
    refine ⟨fun u hu => ?_, (‖a - ((al - 1 : ℝ) : ℂ)‖ + ‖a - ((al - 1 : ℝ) : ℂ)‖ / δ + 2 * Real.pi) * ‖N‖,
      fun u hu => ?_⟩
    · exact ((analyticAt_logarithmBranch (hs.trans_lt hu.1) (fun e => hne u hu (by rw [e]))
        (fun e => hne u hu e.1)).differentiableAt.smul_const N).differentiableWithinAt
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_right (lo_norm_le (hs.trans_lt hu.1) hδ ?_) (norm_nonneg N)
      have := abs_re_le_norm (u - a)
      rw [sub_re] at this
      exact (hd u hu).trans this

end AbsoluteGrothendieck.RiemannExistenceFunctionRing.Lo
