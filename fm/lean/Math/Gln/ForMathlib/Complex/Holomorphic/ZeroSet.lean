import Gln.ForMathlib.Complex.Holomorphic.Osgood
import Gln.ForMathlib.Complex.Holomorphic.VanishingOrder

open Filter MeasureTheory Metric Set Topology

theorem AnalyticOnNhd.exists_ne_zero_and_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : ℂ → F} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (ne : f 0 ≠ 0) :
    ∃ g, AnalyticOnNhd ℂ g (closedBall 0 1) ∧
      ∀ t ∈ closedBall 0 1, g t ≠ 0 ∧ ∃ s : ℂ, f t = s • g t := by
  have centre : (0 : ℂ) ∈ closedBall 0 1 := by simp
  have order (t : closedBall (0 : ℂ) 1) : meromorphicOrderAt f t ≠ ⊤ :=
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_closedBall centre
      t.2 (by simp [(hf 0 centre).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 ne])
  let D := MeromorphicOn.divisor f (closedBall 0 1)
  let p := ∏ᶠ u, (· - u) ^ D u
  obtain ⟨g, hg, g_ne, eq : f =ᶠ[codiscreteWithin (closedBall 0 1)] p • g⟩ :=
    hf.meromorphicOn.extract_zeros_poles order (D.finiteSupport (isCompact_closedBall 0 1))
  have hp (t) : AnalyticAt ℂ p t :=
    Function.FactorizedRational.analyticAt (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf t)
  have near : ∀ᶠ t in 𝓝[≠] 0, f t = (p • g) t := by
    filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 eq 0 centre,
      nhdsWithin_le_nhds (closedBall_mem_nhds 0 one_pos)] with t same mem
    exact same.resolve_right (· mem)
  have everywhere : EqOn f (p • g) (closedBall 0 1) := hf.eqOn_of_preconnected_of_frequently_eq
    (fun t ht ↦ (hp t).smul (hg t ht)) isPreconnected_closedBall centre near.frequently
  exact ⟨g, hg, fun t ht ↦ ⟨g_ne ⟨t, ht⟩, p t, everywhere ht⟩⟩

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {g : E → F} {c : E} {U : Set E}

theorem not_eventuallyEq_zero_of_exists_ne_zero (hU : IsPreconnected U) (hg : AnalyticOnNhd ℂ g U)
    (hne : ∃ z ∈ U, g z ≠ 0) (hc : c ∈ U) : ¬g =ᶠ[𝓝 c] 0 := by
  obtain ⟨z, hz, hgz⟩ := hne
  exact fun hzero ↦ hgz (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hc hzero hz)

variable [CompleteSpace F]

theorem exists_line_not_eventuallyEq_zero (hg : AnalyticAt ℂ g c) (hne : ¬g =ᶠ[𝓝 c] 0) :
    ∃ v : E, ¬(fun t : ℂ ↦ g (c + t • v)) =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, analytic⟩ := nhds_basis_closedBall.eventually_iff.1 hg.eventually_analyticAt
  obtain ⟨y, ne_zero, hy⟩ :=
    ((not_eventually.1 hne).and_eventually (closedBall_mem_nhds c hr)).exists
  have on_line : AnalyticOnNhd ℂ (fun t : ℂ ↦ g (c + t • (y - c))) (closedBall 0 1) := by
    refine fun t ht ↦ (analytic ?_).comp_of_eq (by fun_prop) rfl
    grw [add_mem_closedBall_iff_norm, norm_smul, mem_closedBall_zero_iff.1 ht, one_mul,
      mem_closedBall_iff_norm.1 hy]
  exact ⟨y - c, not_eventuallyEq_zero_of_exists_ne_zero isPreconnected_closedBall on_line
    ⟨1, by simp, by simpa using ne_zero⟩ (by simp)⟩

variable {q : E × ℂ → F} {t₀ : ℂ}

omit [CompleteSpace F] in
theorem exists_eventually_forall_sphere_ne_zero (hq : AnalyticAt ℂ q (c, t₀))
    (hne : ¬(fun t ↦ q (c, t)) =ᶠ[𝓝 t₀] 0)
    {P : E × ℂ → Prop} (hP : ∀ᶠ y in 𝓝 (c, t₀), P y) : ∃ ρ > 0, ∀ᶠ z in 𝓝 c,
      (∀ t ∈ closedBall t₀ ρ, P (z, t)) ∧ ∀ t ∈ sphere t₀ ρ, q (z, t) ≠ 0 := by
  have regular : ∀ᶠ t in 𝓝 t₀, ContinuousAt q (c, t) ∧ ∀ᶠ y in 𝓝 (c, t), P y :=
    (hq.eventually_continuousAt.and hP.eventually_nhds).curry_nhds.self_of_nhds
  have ne_zero : ∀ᶠ t in 𝓝 t₀, t ≠ t₀ → q (c, t) ≠ 0 := eventually_nhdsWithin_iff.1 <|
    hq.curry_right.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
  choose ρ hρ near isolated using nhds_basis_closedBall.eventually_iff.1 (regular.and ne_zero)
  refine ⟨ρ, hρ, .and ?_ ?_⟩
  · exact (isCompact_closedBall t₀ ρ).eventually_forall_of_forall_eventually fun t ht ↦ (near ht).2
  · refine (isCompact_sphere t₀ ρ).eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have mem := sphere_subset_closedBall ht
    exact (near mem).1.eventually_ne (isolated mem (ne_of_mem_sphere ht hρ.ne'))

theorem eventually_exists_eq_zero {q : E × ℂ → ℂ} (hq : AnalyticAt ℂ q (c, t₀))
    (hne : ¬(fun t ↦ q (c, t)) =ᶠ[𝓝 t₀] 0) (zero : q (c, t₀) = 0) {O : Set ℂ} (hO : O ∈ 𝓝 t₀) :
    ∀ᶠ z in 𝓝 c, ∃ t ∈ O, q (z, t) = 0 := by
  obtain ⟨ρ, pos, discs⟩ := exists_eventually_forall_sphere_ne_zero hq hne
    (hq.eventually_analyticAt.and (continuousAt_snd hO))
  obtain ⟨disc, rim⟩ := discs.self_of_nhds
  have small : ∀ᶠ z in 𝓝 c, ∀ t ∈ sphere t₀ ρ, ‖q (z, t₀) / q (z, t)‖ ≤ 2⁻¹ :=
    (isCompact_sphere ..).eventually_forall_of_forall_eventually fun t ht ↦
      (hq.curry_left.continuousAt.fst'.div (disc t ht.le).1.continuousAt
        (rim t ht)).norm.eventually_le_const (by simp [zero])
  filter_upwards [discs, small] with z ⟨disc, _⟩ small
  by_contra! ne
  have inverse : DifferentiableOn ℂ (fun t ↦ q (z, t₀) / q (z, t)) (closedBall t₀ ρ) := fun t ht ↦
    (analyticAt_const.div (disc t ht).1.curry_right (ne t (disc t ht).2)).differentiableWithinAt
  have centre : ‖q (z, t₀) / q (z, t₀)‖ ≤ 2⁻¹ := Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball (inverse.diffContOnCl_ball subset_rfl) (small · <| frontier_ball_subset_sphere ·)
    (subset_closure (mem_ball_self pos))
  norm_num [ne t₀ (mem_of_mem_nhds hO)] at centre

omit [CompleteSpace F] in
theorem _root_.AnalyticAt.comp_fst_add_snd_smul (hg : AnalyticAt ℂ g c) (v : E) :
    AnalyticAt ℂ (fun y : E × ℂ ↦ g (y.1 + y.2 • v)) (c, 0) :=
  hg.comp_of_eq (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) (by simp)

theorem ae_fderiv_eq_zero_of_eq_zero {ι : Type} [Fintype ι] (g : (ι → ℂ) → ℂ) :
    ∀ᵐ z, DifferentiableAt ℂ g z → g z = 0 → fderiv ℂ g z = 0 := by
  let Z := {z | DifferentiableAt ℂ g z ∧ g z = 0 ∧ fderiv ℂ g z ≠ 0}
  have direction : ∀ z ∈ Z, ∃ w, fderiv ℂ g z w = 1 := fun z ⟨_, _, ne⟩ ↦
    (fderiv ℂ g z).toLinearMap.surjective (mod_cast ne) 1
  choose! w hw using direction
  let A (z) := (1 - (fderiv ℂ g z).smulRight (w z)).restrictScalars ℝ
  have derivative (z) (hz : z ∈ Z) : HasFDerivWithinAt id (A z) Z z := by
    have moved : HasFDerivAt (fun y ↦ y - g y • w z) (A z) z :=
      ((hasFDerivAt_id z).sub (hz.1.hasFDerivAt.smul_const (w z))).restrictScalars ℝ
    exact moved.hasFDerivWithinAt.congr' (fun y ⟨_, zero, _⟩ ↦ by simp [zero]) hz
  have singular (z) (hz : z ∈ Z) : (A z).det = 0 :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.2 <| (Submodule.ne_bot_iff _).2
      ⟨w z, by simp [A, hw z hz], fun zero ↦ by simpa [zero] using hw z hz⟩
  have null : volume (id '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume derivative singular
  simpa [ae_iff, Z] using null

theorem eventually_eventuallyEq_zero [FiniteDimensional ℂ E] {l : Filter E} [CountableInterFilter l]
    (flat : ∀ g : E → ℂ, ∀ᶠ z in l, AnalyticAt ℂ g z → g z = 0 → fderiv ℂ g z = 0) (g : E → ℂ) :
    ∀ᶠ z in l, AnalyticAt ℂ g z → g z = 0 → g =ᶠ[𝓝 z] 0 := by
  suffices orders : ∀ t, ∀ᶠ z in l, AnalyticAt ℂ g z → g z = 0 → VanishesToOrder g z t from
    (eventually_countable_forall.2 orders).mono fun z order hg zero ↦
      hg.eventuallyEq_zero_of_forall_vanishesToOrder (order · hg zero)
  intro t
  induction t generalizing g with
  | zero => exact .of_forall fun z hg _ ↦ hg.vanishesToOrder_zero
  | succ t ih =>
    let b := Module.finBasis ℂ E
    filter_upwards
      [flat g, eventually_all.2 fun i ↦ ih (fderiv ℂ g · (b i))] with z flat partials hg zero
    have analytic (i) : AnalyticAt ℂ (fderiv ℂ g · (b i)) z :=
      ((ContinuousLinearMap.apply ℂ ℂ (b i)).analyticAt _).comp hg.fderiv
    exact hg.vanishesToOrder_succ b zero fun i ↦ partials i (analytic i) (by simp [flat hg zero])

theorem _root_.Differentiable.ae_eq_zero_of_apply_eq_zero {ι : Type} [Fintype ι]
    {g : (ι → ℂ) → ℂ} (hg : Differentiable ℂ g) : ∀ᵐ z, g z = 0 → g = 0 := by
  have critical (f : (ι → ℂ) → ℂ) : ∀ᵐ z, AnalyticAt ℂ f z → f z = 0 → fderiv ℂ f z = 0 :=
    (ae_fderiv_eq_zero_of_eq_zero f).mono fun z flat hf ↦ flat hf.differentiableAt
  have analytic : AnalyticOnNhd ℂ g univ := fun z _ ↦ hg.analyticAt_of_finiteDimensional z
  have germ : ∀ᵐ z, AnalyticAt ℂ g z → g z = 0 → g =ᶠ[𝓝 z] 0 :=
    eventually_eventuallyEq_zero critical g
  filter_upwards [germ] with z near zero
  exact analytic.eq_of_eventuallyEq analyticOnNhd_const (near (analytic z trivial) zero)

theorem eqOn_zero_or_eqOn_zero_of_mul_eqOn_zero {f g : E → ℂ} (hU : IsOpen U)
    (hU' : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (zero : EqOn (f * g) 0 U) :
    EqOn f 0 U ∨ EqOn g 0 U := by
  refine or_iff_not_imp_left.2 fun nonzero ↦ ?_
  obtain ⟨c, hc, ne⟩ : ∃ c ∈ U, f c ≠ 0 := by simpa [EqOn] using nonzero
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU' hc ?_
  filter_upwards [hU.mem_nhds hc, (hf c hc).continuousAt.eventually_ne ne] with z hz hfz
  exact (mul_eq_zero.1 (zero hz)).resolve_left hfz

end SeveralVariables
