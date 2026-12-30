import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.Osgood

open Filter Topology Set Metric
namespace MumfordTateTateForms.LG.LevelRing.K
variable {n : ℕ} {T : Set (Fin n → ℂ)} {F G : (Fin n → ℂ) → ℂ}

theorem dense_ne (o : IsOpen T) (c : IsPreconnected T) (h : AnalyticOnNhd ℂ F T) (hn : ∃ z ∈ T, F z ≠ 0) :
    Dense {z : T | F z ≠ 0} := by
  obtain ⟨z, hz, hn⟩ := hn
  refine dense_iff_inter_open.2 fun V oV ⟨x, hx⟩ => by_contra fun e => hn ?_
  refine h.eqOn_zero_of_preconnected_of_eventuallyEq_zero c x.2 ?_ hz
  filter_upwards [(o.isOpenMap_subtype_val V oV).mem_nhds ⟨x, hx, rfl⟩]
  rintro _ ⟨y, hy, rfl⟩
  exact by_contra fun k => e ⟨y, hy, k⟩

theorem open_ne (h : AnalyticOnNhd ℂ F T) : IsOpen {z : T | F z ≠ 0} :=
  isOpen_ne_fun h.continuousOn.restrict continuous_const

theorem open_ne' (o : IsOpen T) (h : AnalyticOnNhd ℂ F T) : IsOpen {z ∈ T | F z ≠ 0} :=
  h.continuousOn.isOpen_inter_preimage o isOpen_compl_singleton

theorem eq_of_dense {D : Set T} (hD : Dense D) (h : AnalyticOnNhd ℂ F T) (k : AnalyticOnNhd ℂ G T)
    (e : ∀ z ∈ D, F z = G z) : ∀ z ∈ T, F z = G z := fun z hz =>
  congrFun (Continuous.ext_on hD h.continuousOn.restrict k.continuousOn.restrict e) ⟨z, hz⟩

theorem cancel (o : IsOpen T) (c : IsPreconnected T) (h : AnalyticOnNhd ℂ F T) (k : AnalyticOnNhd ℂ G T)
    (hn : ∃ z ∈ T, F z ≠ 0) (e : ∀ z ∈ T, F z * G z = 0) : ∀ z ∈ T, G z = 0 :=
  eq_of_dense (dense_ne o c h hn) k analyticOnNhd_const fun z hz => (mul_eq_zero.1 (e z z.2)).resolve_left hz

theorem conn (o : IsOpen T) (c : IsPreconnected T) (h : AnalyticOnNhd ℂ F T) :
    IsPreconnected {z ∈ T | F z ≠ 0} := by
  classical
  rintro u v ou ov s ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra e
  have z0 : ∀ z ∈ T, F z ≠ 0 → z ∈ v → u.indicator (fun z => F z * F z) =ᶠ[𝓝 z] 0 := fun z hz h0 hv => by
    filter_upwards [(open_ne' o h).mem_nhds ⟨hz, h0⟩, ov.mem_nhds hv] with y h1 h2
    exact indicator_of_notMem (fun k => e ⟨y, h1, k, h2⟩) _
  have d : DifferentiableOn ℂ (u.indicator fun z => F z * F z) T := fun z hz => by
    refine DifferentiableAt.differentiableWithinAt ?_
    have dz := (h z hz).differentiableAt
    by_cases h0 : F z = 0
    · have h1 := dz.hasFDerivAt.mul dz.hasFDerivAt
      rw [h0, zero_smul, add_zero] at h1
      refine (show HasFDerivAt _ (0 : (Fin n → ℂ) →L[ℂ] ℂ) z from ?_).differentiableAt
      rw [hasFDerivAt_iff_isLittleO] at h1 ⊢
      refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound' (.of_forall fun y => ?_)) h1
      have : u.indicator (fun z => F z * F z) z = 0 := by simp [indicator, h0]
      simp only [this, Pi.mul_apply, h0, mul_zero, sub_zero, ContinuousLinearMap.zero_apply]
      exact norm_indicator_le_norm_self _ _
    · rcases s ⟨hz, h0⟩ with k | k
      · refine (dz.mul dz).congr_of_eventuallyEq ?_
        filter_upwards [ou.mem_nhds k] with y hy
        exact indicator_of_mem hy _
      · exact (differentiableAt_const 0).congr_of_eventuallyEq (z0 z hz h0 k)
  have := (osgood_analyticOnNhd_of_differentiableOn o d).eqOn_zero_of_preconnected_of_eventuallyEq_zero c hb.1 (z0 b hb.1 hb.2 hbv) ha.1
  rw [indicator_of_mem hau] at this
  exact mul_ne_zero ha.2 ha.2 this

theorem root_near (h : Differentiable ℂ F) {x₀ v : Fin n → ℂ} (h0 : F x₀ = 0) (hv : F (x₀ + v) ≠ 0)
    {U : Set (Fin n → ℂ)} (hU : U ∈ 𝓝 x₀) : ∀ᶠ x in 𝓝 x₀, ∃ t : ℂ, x + t • v ∈ U ∧ F (x + t • v) = 0 := by
  have d : ∀ x, Differentiable ℂ fun t : ℂ => F (x + t • v) := fun x => by fun_prop
  have e1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F (x₀ + t • v) ≠ 0 := by
    refine ((d x₀).analyticAt 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e => hv ?_
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun t _ => (d x₀).analyticAt t)
      isPreconnected_univ (mem_univ 0) e (mem_univ 1)
    simpa using this
  have e2 : ∀ᶠ t in 𝓝 (0 : ℂ), x₀ + t • v ∈ interior U :=
    (show ContinuousAt (fun t : ℂ => x₀ + t • v) 0 by fun_prop).eventually_mem
      (by simpa using hU)
  obtain ⟨ρ, hρ, hb⟩ := nhds_basis_closedBall.eventually_iff.1 ((eventually_nhdsWithin_iff.1 e1).and e2)
  have cF := h.continuous
  have e3 : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ sphere (0 : ℂ) ρ, ‖F x‖ < ‖F (x + t • v)‖ := by
    refine (isCompact_sphere 0 ρ).eventually_forall_of_forall_eventually fun t ht => ?_
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp only [h0, norm_zero, norm_pos_iff]
    refine (hb (sphere_subset_closedBall ht)).1 fun k => ?_
    rw [mem_singleton_iff.1 k] at ht
    simp at ht
    exact hρ.ne ht
  have e4 : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ closedBall (0 : ℂ) ρ, x + t • v ∈ interior U := by
    refine (isCompact_closedBall 0 ρ).eventually_forall_of_forall_eventually fun t ht => ?_
    exact (show ContinuousAt (fun z : (Fin n → ℂ) × ℂ => z.1 + z.2 • v) (x₀, t) by fun_prop).eventually_mem
      (isOpen_interior.mem_nhds (hb ht).2)
  filter_upwards [e3, e4] with x a b
  by_contra k
  have nz : ∀ t ∈ closure (ball (0 : ℂ) ρ), F (x + t • v) ≠ 0 := fun t ht e =>
    k ⟨t, interior_subset (b t (closure_ball_subset_closedBall ht)), e⟩
  obtain ⟨t, ht, m⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.2 hρ)
    ((d x).diffContOnCl.inv nz)
  have m0 := m (subset_closure (mem_ball_self hρ))
  have n0 := nz 0 (subset_closure (mem_ball_self hρ))
  simp only [mem_setOf_eq, Function.comp, Pi.inv_apply, zero_smul, add_zero, norm_inv] at m0 n0
  exact (inv_strictAnti₀ (norm_pos_iff.2 n0) (a t (frontier_ball_subset_sphere ht))).not_ge m0

theorem analyticOnNhd_mvPolynomial_aeval {R : Type} [CommRing R] [Algebra R ℂ] {m : ℕ} {y : (Fin n → ℂ) → Fin m → ℂ} (h : AnalyticOnNhd ℂ y T)
    (P : MvPolynomial (Fin m) R) : AnalyticOnNhd ℂ (fun τ => MvPolynomial.aeval (y τ) P) T := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, MvPolynomial.aeval_X]; exact a.mul (analyticOnNhd_pi_iff.1 h i)

theorem poly_zero {R : Type} [CommRing R] [Algebra R ℂ] [FaithfulSMul R ℂ] {P : MvPolynomial (Fin n) R} {x₀ : Fin n → ℂ}
    (h : ∀ᶠ x in 𝓝 x₀, MvPolynomial.aeval x P = 0) : P = 0 := by
  refine MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective R ℂ) (MvPolynomial.funext fun x => ?_)
  have := (analyticOnNhd_mvPolynomial_aeval (T := univ) analyticOnNhd_id P).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ x₀) h (mem_univ x)
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_zero, map_zero]
  exact this

end MumfordTateTateForms.LG.LevelRing.K
