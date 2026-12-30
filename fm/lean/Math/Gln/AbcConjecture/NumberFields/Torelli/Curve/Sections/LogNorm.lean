import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace SectionLogNorm

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
private theorem dz_dzBar_inner {y w : ℂ → W} {z : ℂ} (hy : DifferentiableAt ℂ y z)
    (hw : DifferentiableAt ℂ w z) :
    dz (fun u => ⟪y u, w u⟫_ℂ) z = ⟪y z, deriv w z⟫_ℂ ∧
      dzBar (fun u => ⟪y u, w u⟫_ℂ) z = ⟪deriv y z, w z⟫_ℂ := by
  have hY := hy.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hW := hw.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hI := hY.inner ℂ hW
  have key : ∀ v : ℂ, fderiv ℝ (fun u => ⟪y u, w u⟫_ℂ) z v =
      v * ⟪y z, deriv w z⟫_ℂ + conj v * ⟪deriv y z, w z⟫_ℂ := by
    intro v
    rw [hI.fderiv]
    simp [fderivInnerCLM_apply, inner_smul_left, inner_smul_right]
  constructor
  · rw [dz, key, key]
    simp only [map_one, one_mul, conj_I]
    ring_nf
    rw [I_sq]
    ring
  · rw [dzBar, key, key]
    simp only [map_one, one_mul, conj_I]
    ring_nf
    rw [I_sq]
    ring

omit [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private theorem log_normSq_eq {n : ℕ} {s : W → ℂ} {y : W} (hs : s y ≠ 0) :
    Real.log (‖s y‖ ^ 2) = Real.log (‖hol n s y‖ ^ 2) - π * n * ‖y‖ ^ 2 := by
  have hw : ‖exp (π * n * (‖y‖ ^ 2 : ℝ) / 2 : ℂ)‖ = Real.exp (π * n * ‖y‖ ^ 2 / 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [mul_re, div_re, ofReal_re, ofReal_im, natCast_re, natCast_im]
    simp
    ring
  have h2 : ‖hol n s y‖ ^ 2 = Real.exp (π * n * ‖y‖ ^ 2) * ‖s y‖ ^ 2 := by
    rw [hol, norm_mul, hw, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [h2, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  ring

omit [FiniteDimensional ℂ W] in
private theorem inner_self_eq_ofReal (x : W) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K]

variable [UptoZeros] {Λ : AddSubgroup W} [DiscreteTopology Λ]

private theorem local_eq (c : Curve Λ) {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (e : W) (P : c.C) :
    ∀ᶠ z in 𝓝 (c.pt P), hol n s (c.lf P z - e) ≠ 0 →
      ((Real.log (‖s (c.x (c.loc P z) - e)‖ ^ 2) : ℝ) : ℂ) =
        ((Real.log (‖hol n s (c.lf P z - e)‖ ^ 2) - π * n * ‖c.lf P z - e‖ ^ 2 : ℝ) : ℂ) := by
  have hp : ∀ l ∈ Λ, ∀ y, (fun y => ((Real.log (‖s (y - e)‖ ^ 2) : ℝ) : ℂ)) (y + l) =
      (fun y => ((Real.log (‖s (y - e)‖ ^ 2) : ℝ) : ℂ)) y := by
    intro l hl y
    simp only
    rw [add_sub_right_comm, h.norm_add hl]
  have hr := c.curve_chartCoeff_periodic (f := fun y => ((Real.log (‖s (y - e)‖ ^ 2) : ℝ) : ℂ)) hp P
  rw [Surf.chartCoeff_type_zero_zero] at hr
  filter_upwards [hr] with z hz hF
  rw [hz, log_normSq_eq]
  intro h0
  exact hF (by simp [hol, h0])

omit [DiscreteTopology Λ] in
private theorem analyticAt_hol_localLift_and_localLift (c : Curve Λ) {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (e : W)
    (P : c.C) : ∀ᶠ z in 𝓝 (c.pt P), AnalyticAt ℂ (fun u => hol n s (c.lf P u - e)) z ∧
      AnalyticAt ℂ (c.lf P) z := by
  filter_upwards [(c.an P).eventually_analyticAt] with z hz
  exact ⟨(h.analytic _).comp (hz.sub analyticAt_const), hz⟩

private theorem logFn_part {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C}
    (h : Level Λ n s) (hZ : c.Zeros n s e Z) :
    c.LogFn (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ))
      ((divisorOfMultiset Z).mapRange (↑) Int.cast_zero) := by
  intro P
  obtain ⟨k, hk, hd⟩ : ∃ k : ℕ, analyticOrderAt (fun z => hol n s (c.lf P z - e)) (c.pt P) = k ∧
      divisorOfMultiset Z P = k := ⟨_, hZ P, multisetDivisor_apply Z P⟩
  have hm : ((divisorOfMultiset Z).mapRange ((↑) : ℤ → ℂ) Int.cast_zero) P = (k : ℂ) := by
    simp [Finsupp.mapRange_apply, hd]
  obtain ⟨g, hg, hg0, hFg⟩ :=
    ((analyticAt_hol_localLift_and_localLift c h e P).self_of_nhds.1.analyticOrderAt_eq_natCast).1 hk
  refine ⟨fun z => ((Real.log (‖g z‖ ^ 2) - π * n * ‖c.lf P z - e‖ ^ 2 : ℝ) : ℂ), ?_, ?_⟩
  · have h1 : ContDiffAt ℝ 2 (fun z => ‖g z‖ ^ 2) (c.pt P) :=
      (contDiff_norm_sq ℂ).contDiffAt.comp _ (hg.contDiffAt.restrict_scalars ℝ)
    have h2 : ContDiffAt ℝ 2 (fun z => ‖c.lf P z - e‖ ^ 2) (c.pt P) :=
      (contDiff_norm_sq ℂ).contDiffAt.comp _
        (((c.an P).sub analyticAt_const).contDiffAt.restrict_scalars ℝ)
    have h3 := (h1.log (by positivity)).sub (h2.const_smul (π * n))
    exact ofRealCLM.contDiff.contDiffAt.comp _ h3
  · filter_upwards [local_eq c h e P, hFg, hg.continuousAt.eventually_ne hg0] with z hl hFz hgz hcase
    have hzk : ‖z - c.pt P‖ ^ k ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0]
      · rcases hcase with h1 | h1
        · exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 h1))
        · rw [hm] at h1
          exact absurd (Nat.cast_eq_zero.1 h1) h0.ne'
    have hF : hol n s (c.lf P z - e) ≠ 0 := by
      rw [hFz, smul_eq_mul]
      exact mul_ne_zero (by rw [← norm_ne_zero_iff, norm_pow]; exact hzk) hgz
    rw [hl hF, hFz, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
      Real.log_mul (by rw [← pow_mul, mul_comm, pow_mul]; exact pow_ne_zero 2 hzk) (by positivity),
      Real.log_pow, hm]
    push_cast
    ring

omit [FiniteDimensional ℂ W] [UptoZeros] [DiscreteTopology Λ] in
private theorem dz_log_normSq_section_lift (c : Curve Λ) {n : ℕ} {s : W → ℂ} (e : W) (P : c.C)
    {u : ℂ} (hF : AnalyticAt ℂ (fun u => hol n s (c.lf P u - e)) u) (hl : AnalyticAt ℂ (c.lf P) u)
    (h0 : hol n s (c.lf P u - e) ≠ 0) :
    dz (fun z => ((Real.log (‖hol n s (c.lf P z - e)‖ ^ 2) - π * n * ‖c.lf P z - e‖ ^ 2 : ℝ) : ℂ)) u =
      deriv (fun u => hol n s (c.lf P u - e)) u / hol n s (c.lf P u - e) -
        π * n * ⟪c.lf P u - e, deriv (c.lf P) u⟫_ℂ := by
  have hy : AnalyticAt ℂ (fun z => c.lf P z - e) u := hl.sub analyticAt_const
  have hfun : (fun z => ((Real.log (‖hol n s (c.lf P z - e)‖ ^ 2) -
      π * n * ‖c.lf P z - e‖ ^ 2 : ℝ) : ℂ)) = fun z =>
      ((Real.log (‖hol n s (c.lf P z - e)‖ ^ 2) : ℝ) : ℂ) -
        π * n * ⟪c.lf P z - e, c.lf P z - e⟫_ℂ := by
    funext z
    rw [inner_self_eq_ofReal]
    push_cast
    ring
  have d1 : DifferentiableAt ℝ (fun z => ((Real.log (‖hol n s (c.lf P z - e)‖ ^ 2) : ℝ) : ℂ)) u :=
    ofRealCLM.differentiableAt.comp _
      (((hF.differentiableAt.restrictScalars ℝ).norm_sq ℂ).log (by positivity))
  have d2 : DifferentiableAt ℝ (fun z => (π : ℂ) * n * ⟪c.lf P z - e, c.lf P z - e⟫_ℂ) u :=
    ((hy.differentiableAt.restrictScalars ℝ).inner ℂ
      (hy.differentiableAt.restrictScalars ℝ)).const_mul _
  rw [hfun, wirtingerDz_sub d1 d2, wirtingerDz_log_normSq hF.differentiableAt h0, wirtingerDz_const_mul,
    (dz_dzBar_inner hy.differentiableAt hy.differentiableAt).1, deriv_sub_const]

private theorem local_eq' {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C}
    (h : Level Λ n s) (hZ : c.Zeros n s e Z) {P : c.C} (hP : P ∉ Z) :
    hol n s (c.lf P (c.pt P) - e) ≠ 0 ∧
    ((fun z => ((Real.log (‖s (c.x (c.loc P z) - e)‖ ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 (c.pt P)]
      fun z => ((Real.log (‖hol n s (c.lf P z - e)‖ ^ 2) - π * n * ‖c.lf P z - e‖ ^ 2 : ℝ) : ℂ)) ∧
    ∀ᶠ z in 𝓝 (c.pt P), hol n s (c.lf P z - e) ≠ 0 := by
  classical
  have ha := (analyticAt_hol_localLift_and_localLift c h e P).self_of_nhds.1
  have h0 : hol n s (c.lf P (c.pt P) - e) ≠ 0 := by
    refine ha.analyticOrderAt_eq_zero.1 ?_
    rw [hZ P, Multiset.count_eq_zero.2 hP]
    simp
  have hne := ha.continuousAt.eventually_ne h0
  refine ⟨h0, ?_, hne⟩
  filter_upwards [local_eq c h e P, hne] with z h1 h2 using h1 h2

private theorem del_part {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C}
    (h : Level Λ n s) (hZ : c.Zeros n s e Z) {P : c.C} (hP : P ∉ Z) :
    c.del 0 (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) P = logNormSqDeriv n s (c.vel P) (c.x P - e) := by
  obtain ⟨h0, hE, -⟩ := local_eq' h hZ hP
  have ha := (analyticAt_hol_localLift_and_localLift c h e P).self_of_nhds
  have hd : deriv (fun u => hol n s (c.lf P u - e)) (c.pt P) =
      fderiv ℂ (hol n s) (c.lf P (c.pt P) - e) (deriv (c.lf P) (c.pt P)) := by
    rw [← deriv_sub_const e]
    exact fderiv_comp_deriv (l := hol n s) (f := fun u => c.lf P u - e) _
      (h.analytic _).differentiableAt (ha.2.sub analyticAt_const).differentiableAt
  rw [Surf.del, Surf.chartCoeff_type_zero_zero, wirtingerDz_congr hE, dz_log_normSq_section_lift c e P ha.1 ha.2 h0, hd]
  rfl

private theorem lap_part {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C}
    (h : Level Λ n s) (hZ : c.Zeros n s e Z) {P : c.C} (hP : P ∉ Z) :
    c.lap (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) P = -π * n * c.mu P := by
  obtain ⟨h0, hE, hne⟩ := local_eq' h hZ hP
  have ha := (analyticAt_hol_localLift_and_localLift c h e P).self_of_nhds
  have hE' : dz (fun z => ((Real.log (‖s (c.x (c.loc P z) - e)‖ ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 (c.pt P)]
      fun u => deriv (fun u => hol n s (c.lf P u - e)) u / hol n s (c.lf P u - e) -
        π * n * ⟪c.lf P u - e, deriv (c.lf P) u⟫_ℂ := by
    filter_upwards [hE.eventuallyEq_nhds, analyticAt_hol_localLift_and_localLift c h e P, hne] with z hz hb hz0
    rw [wirtingerDz_congr hz, dz_log_normSq_section_lift c e P hb.1 hb.2 hz0]
  have hy : DifferentiableAt ℂ (fun z => c.lf P z - e) (c.pt P) :=
    (ha.2.sub analyticAt_const).differentiableAt
  have hw : DifferentiableAt ℂ (deriv (c.lf P)) (c.pt P) := ha.2.deriv.differentiableAt
  have d1 : DifferentiableAt ℂ (fun u => deriv (fun u => hol n s (c.lf P u - e)) u /
      hol n s (c.lf P u - e)) (c.pt P) :=
    ha.1.deriv.differentiableAt.div ha.1.differentiableAt h0
  have d2 : DifferentiableAt ℝ (fun u => (π : ℂ) * n * ⟪c.lf P u - e, deriv (c.lf P) u⟫_ℂ)
      (c.pt P) :=
    ((hy.restrictScalars ℝ).inner ℂ (hw.restrictScalars ℝ)).const_mul _
  rw [Surf.lap, Surf.delBar₂, dzBar_congr Surf.chartCoeff_del_eventuallyEq_dz, Surf.chartCoeff_type_zero_zero, dzBar_congr hE',
    dzBar_sub (d1.restrictScalars ℝ) d2, dzBar_eq_zero_of_holomorphic d1, dzBar_const_mul, (dz_dzBar_inner hy hw).2,
    deriv_sub_const, Curve.mu, Curve.vel, inner_self_eq_ofReal]
  push_cast
  ring

private theorem card_part {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C}
    (h : Level Λ n s) (hZ : c.Zeros n s e Z) : (Z.card : ℂ) = n * c.deg := by
  classical
  have h1 := Surf.LogFn.int_lap (logFn_part h hZ)
  have h2 : c.int (c.lap fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) =
      c.int (fun P => (-π * n) * c.mu P) := by
    apply Surf.int_congr
    refine Filter.eventually_cofinite.2 ((Z.toFinset.finite_toSet).subset fun P hP => ?_)
    by_contra hZP
    exact hP (lap_part h hZ (by simpa using hZP))
  have h3 : (((divisorOfMultiset Z).mapRange ((↑) : ℤ → ℂ) Int.cast_zero).sum fun _ r => r) = Z.card := by
    rw [Finsupp.sum_mapRange_index (fun _ => rfl), ← Int.cast_natCast (R := ℂ), ← multisetDivisor_degree Z]
    show _ = ((∑ i ∈ (divisorOfMultiset Z).support, divisorOfMultiset Z i : ℤ) : ℂ)
    push_cast
    rfl
  rw [h2, Surf.int_const_mul, h3] at h1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold Curve.deg
  apply mul_left_cancel₀ hπ
  linear_combination h1

end SectionLogNorm

open SectionLogNorm in
theorem logNormSectionLemmas_holds : LogNormSectionLemmasOf := by
  intro _
  exact ⟨fun h hZ => ⟨logFn_part h hZ, fun P hP => ⟨del_part h hZ hP, lap_part h hZ hP⟩⟩,
    fun h hZ => card_part h hZ⟩

end AbcNumberFields.Torelli
