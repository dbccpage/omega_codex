import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Curve.FamilyZeroSums.ArgumentPrinciple
import Gln.AbcConjecture.NumberFields.Torelli.Curve.FamilyZeroSums.LogDerivative

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped Topology Real

namespace DiscZeroSums

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
private theorem deriv_slice {f : ℂ × E → ℂ} {z : ℂ} {y : E} (hf : DifferentiableAt ℂ f (z, y)) :
    deriv (fun u => f (u, y)) z = fderiv ℂ f (z, y) (1, 0) := by
  have hl : HasDerivAt (fun u : ℂ => (u, y)) ((1 : ℂ), (0 : E)) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z y)
  exact (hf.hasFDerivAt.comp_hasDerivAt z hl).deriv

omit [FiniteDimensional ℂ E] in
private theorem analyticAt_slice {f : ℂ × E → ℂ} {z : ℂ} {y : E} (h : AnalyticAt ℂ f (z, y)) :
    AnalyticAt ℂ (fun u => f (u, y)) z := by
  have hl : AnalyticAt ℂ (fun u : ℂ => (u, y)) z := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (g := f) (f := fun u : ℂ => (u, y)) (x := z) h hl

private theorem nat_eq_of_norm_lt_one {a b : ℕ} (h : ‖(a : ℂ) - b‖ < 1) : a = b := by
  have h' : ‖((a - b : ℤ) : ℂ)‖ < 1 := by push_cast; exact h
  rw [Complex.norm_intCast] at h'
  have : |((a : ℤ) - b)| < 1 := by exact_mod_cast h'
  have := abs_lt.1 this
  omega

private theorem disc_sum [UptoParam] {f : ℂ × E → ℂ} {c : ℂ} {e : E} {m : ℕ} (h : AnalyticAt ℂ f (c, e))
    (hm : analyticOrderAt (fun z => f (z, e)) c = m) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ A : E → Multiset ℂ,
      A e = Multiset.replicate m c ∧ (∀ᶠ y in 𝓝 e, (A y).card = m ∧ (∀ z ∈ A y, z ∈ ball c r) ∧
        ∀ z ∈ closedBall c r, analyticOrderAt (fun u => f (u, y)) z = ((A y).count z : ℕ)) ∧
      ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) → AnalyticAt ℂ (fun y => ((A y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A y).map g).sum) e v =
          -planeResidue (fun z => fderiv ℂ f (z, e) (0, v) / f (z, e) * deriv g z) c := by
  obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.1 h.eventually_analyticAt
  have hne : ∀ᶠ z in 𝓝[≠] c, f (z, e) ≠ 0 := by
    have ha : AnalyticAt ℂ (fun z => f (z, e)) c := analyticAt_slice h
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exact absurd (analyticOrderAt_eq_top.2 h0) (by rw [hm]; exact ENat.natCast_ne_top m)
    · exact h0
  obtain ⟨ρ, hρ, hρne⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hρ)] with r hr
  have hr0 : 0 < r := hr.1
  have hrε : r < ε := hr.2.trans_le (min_le_left _ _)
  have hrρ : r < ρ := hr.2.trans_le (min_le_right _ _)
  have hmem : ∀ {z : ℂ} {y : E}, dist z c < ε → dist y e < ε → dist (z, y) (c, e) < ε :=
    fun hz hy => by rw [Prod.dist_eq]; exact max_lt hz hy
  have hslice : ∀ y ∈ ball e ε, AnalyticOnNhd ℂ (fun u => f (u, y)) (ball c ε) :=
    fun y hy u hu => analyticAt_slice (hU (hmem hu hy))
  have hoff : ∀ z ∈ closedBall c r, z ≠ c → f (z, e) ≠ 0 := fun z hz hzc =>
    hρne (lt_of_le_of_lt (mem_closedBall.1 hz) hrρ) hzc
  have hsph : ∀ z ∈ sphere c r, f (z, e) ≠ 0 := fun z hz => hoff z (sphere_subset_closedBall hz)
    (by rintro rfl; simp at hz; linarith)
  have hAt : ∀ {z : ℂ} {y : E}, z ∈ closedBall c r → y ∈ ball e ε → AnalyticAt ℂ f (z, y) :=
    fun hz hy => hU (hmem (lt_of_le_of_lt (mem_closedBall.1 hz) hrε) hy)
  have hgood : ∀ᶠ y in 𝓝 e, y ∈ ball e ε ∧ ∀ z ∈ sphere c r, f (z, y) ≠ 0 := by
    refine (show ∀ᶠ y in 𝓝 e, y ∈ ball e ε from ball_mem_nhds e hε).and ((isCompact_sphere c r).eventually_forall_of_forall_eventually
      fun z hz => ?_)
    have hc : ContinuousAt (fun p : E × ℂ => f (p.2, p.1)) (e, z) :=
      ContinuousAt.comp (g := f) (f := Prod.swap) (x := (e, z))
        (hAt (sphere_subset_closedBall hz) (mem_ball_self hε)).continuousAt continuous_swap.continuousAt
    exact hc.eventually_ne (hsph z hz)
  have H : ∀ y, ∃ Z : Multiset ℂ, (y ∈ ball e ε ∧ ∀ z ∈ sphere c r, f (z, y) ≠ 0) →
      (∀ z ∈ Z, z ∈ ball c r) ∧
      (∀ z ∈ closedBall c r, analyticOrderAt (fun u => f (u, y)) z = (Z.count z : ℕ)) ∧
      ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) →
        (2 * π * I)⁻¹ * ∮ z in C(c, r), g z * (deriv (fun u => f (u, y)) z / f (z, y)) =
          (Z.map g).sum := by
    intro y
    by_cases hy : y ∈ ball e ε ∧ ∀ z ∈ sphere c r, f (z, y) ≠ 0
    · obtain ⟨Z, hZ⟩ := ArgumentPrinciple.exists_multiset_zeros hr0 hrε (hslice y hy.1) hy.2
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h' => absurd h' hy⟩
  choose A hA using H
  set F : (ℂ → ℂ) → ℂ × E → ℂ := fun g p => g p.1 * (fderiv ℂ f p (1, 0) / f p) with hF
  have hFan : ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) →
      ∀ z ∈ sphere c r, AnalyticAt ℂ (F g) (z, e) := by
    intro g hg z hz
    have hz' := sphere_subset_closedBall hz
    have h1 : AnalyticAt ℂ (fun p : ℂ × E => fderiv ℂ f p (1, 0)) (z, e) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp
        (hAt hz' (mem_ball_self hε)).fderiv
    exact ((hg z hz').comp analyticAt_fst).mul (h1.div (hAt hz' (mem_ball_self hε)) (hsph z hz))
  have hsum : ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) →
      (fun y => ((A y).map g).sum) =ᶠ[𝓝 e]
        fun y => (2 * π * I)⁻¹ * ∮ z in C(c, r), F g (z, y) := by
    intro g hg
    filter_upwards [hgood] with y hy
    rw [← (hA y hy).2.2 g hg]
    congr 1
    refine circleIntegral.integral_congr hr0.le fun z hz => ?_
    simp only [hF]
    rw [deriv_slice (hAt (sphere_subset_closedBall hz) hy.1).differentiableAt]
  have hP : ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) →
      AnalyticAt ℂ (fun y => ∮ z in C(c, r), F g (z, y)) e ∧
        ∀ v, fderiv ℂ (fun y => ∮ z in C(c, r), F g (z, y)) e v =
          ∮ z in C(c, r), fderiv ℂ (F g) (z, e) (0, v) :=
    fun g hg => circle_param hr0.le (hFan g hg)
  have he : e ∈ ball e ε ∧ ∀ z ∈ sphere c r, f (z, e) ≠ 0 := ⟨mem_ball_self hε, hsph⟩
  have hAe : A e = Multiset.replicate m c := by
    ext z
    rw [Multiset.count_replicate]
    by_cases hz : z ∈ closedBall c r
    · have hcz := (hA e he).2.1 z hz
      by_cases hzc : z = c
      · subst hzc
        simp only [ite_true]
        rw [hm] at hcz
        exact_mod_cast hcz.symm
      · simp only [Ne.symm hzc, ite_false]
        have h0 : analyticOrderAt (fun u => f (u, e)) z = 0 :=
          analyticOrderAt_eq_zero.2 (Or.inr (hoff z hz hzc))
        rw [h0] at hcz
        exact_mod_cast hcz.symm
    · have hzc : z ≠ c := by rintro rfl; exact hz (mem_closedBall_self hr0.le)
      simp only [Ne.symm hzc, ite_false]
      rw [Multiset.count_eq_zero]
      exact fun hz' => hz (ball_subset_closedBall ((hA e he).1 z hz'))
  have hone : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) (closedBall c r) :=
    fun _ _ => analyticAt_const
  have hcard : ∀ᶠ y in 𝓝 e, (A y).card = m := by
    have hcont : ContinuousAt (fun y => (2 * π * I)⁻¹ * ∮ z in C(c, r), F (fun _ => 1) (z, y)) e :=
      (continuousAt_const.mul (hP _ hone).1.continuousAt)
    have hev := hsum _ hone
    have hval : (2 * π * I)⁻¹ * ∮ z in C(c, r), F (fun _ => 1) (z, e) = (m : ℂ) := by
      rw [← hev.eq_of_nhds, hAe]
      simp
    have hlim := hcont.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [hlim, hev] with y hy hy'
    rw [hval, dist_eq_norm, ← hy'] at hy
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at hy
    exact nat_eq_of_norm_lt_one hy
  refine ⟨A, hAe, ?_, fun g hg => ⟨?_, fun v => ?_⟩⟩
  · filter_upwards [hgood, hcard] with y hy hc
    exact ⟨hc, (hA y hy).1, (hA y hy).2.1⟩
  · exact (analyticAt_const.mul (hP g hg).1).congr (hsum g hg).symm
  · rw [(hsum g hg).fderiv_eq, fderiv_const_mul (hP g hg).1.differentiableAt,
      smul_apply, smul_eq_mul, (hP g hg).2 v]
    have hcong : ∮ z in C(c, r), fderiv ℂ (F g) (z, e) (0, v) =
        ∮ z in C(c, r), g z * deriv (fun u => fderiv ℂ f (u, e) (0, v) / f (u, e)) z :=
      circleIntegral.integral_congr hr0.le fun z hz =>
        LogDeriv.fderiv_logDeriv_swap (hAt (sphere_subset_closedBall hz) (mem_ball_self hε)) (hsph z hz)
          (hg z (sphere_subset_closedBall hz)).differentiableAt v
    rw [hcong]
    have hv : ∀ {z : ℂ}, z ∈ closedBall c r →
        AnalyticAt ℂ (fun p : ℂ × E => fderiv ℂ f p (0, v)) (z, e) := fun hz =>
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp
        (hAt hz (mem_ball_self hε)).fderiv
    refine LogDeriv.circleIntegral_mul_deriv hr0 (fun z hz => ?_) ?_ hg
    · have hz1 : z ∈ closedBall c r := hz.1
      exact (analyticAt_slice (hv hz1)).div (analyticAt_slice (hAt hz1 (mem_ball_self hε)))
        (hoff z hz1 hz.2)
    · have hc1 : c ∈ closedBall c r := mem_closedBall_self hr0.le
      exact (analyticAt_slice (hv hc1)).meromorphicAt.div
        (analyticAt_slice (hAt hc1 (mem_ball_self hε))).meromorphicAt

end DiscZeroSums

theorem discSumLemmas_holds : DiscSumLemmasOf := by
  intro _
  exact ⟨fun h hm => DiscZeroSums.disc_sum h hm⟩

end AbcNumberFields.Torelli
