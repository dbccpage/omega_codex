import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergStrictConvexity
open Classical ArtinGalois.TFan ArtinGalois.TFanR Filter Topology MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}

theorem openDualCone_isOpen (hΩ : OpenCone Ω) : IsOpen (openDualCone Ω) := by
  obtain ⟨_, _, _, _, hcone, _⟩ := hΩ
  have hK : IsCompact (closure Ω ∩ Metric.sphere (0 : E) 1) :=
    (isCompact_sphere (0 : E) 1).inter_left isClosed_closure
  have heq : openDualCone Ω = {ξ : E | ∀ x ∈ closure Ω ∩ Metric.sphere (0 : E) 1, 0 < inner ℝ ξ x} := by
    ext ξ
    refine ⟨fun h x hx => h x hx.1 (ne_zero_of_mem_unit_sphere (⟨x, hx.2⟩ : Metric.sphere (0 : E) 1)),
      fun h x hx hx0 => ?_⟩
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hc : ‖x‖⁻¹ • x ∈ closure Ω :=
      map_mem_closure (continuous_const_smul _) hx (fun z hz => hcone z hz _ (inv_pos.2 hn))
    have := h _ ⟨hc, by simp [norm_smul, hx0]⟩
    rw [inner_smul_right] at this
    exact pos_of_mul_pos_right this (inv_pos.2 hn).le
  rw [heq, isOpen_iff_mem_nhds]
  intro ξ hξ
  refine hK.eventually_forall_of_forall_eventually (fun x hx => ?_)
  exact (isOpen_lt continuous_const (by fun_prop : Continuous fun z : E × E => inner ℝ z.1 z.2)).mem_nhds (hξ x hx)

theorem openDualCone_nonempty (hΩ : OpenCone Ω) : (openDualCone Ω).Nonempty := by
  obtain ⟨_, hconv, hne, _, hcone, hpt⟩ := hΩ
  set D : Set E := {ξ | ∀ x ∈ closure Ω, 0 ≤ inner ℝ ξ x} with hD
  have h0 : (0 : E) ∈ closure Ω := by
    obtain ⟨z, hz⟩ := hne
    refine mem_closure_of_tendsto (f := fun t : ℝ => t • z) (b := 𝓝[>] 0) ?_ ?_
    · exact ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using hcone z hz t ht
  have hsm : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 < t → t • x ∈ closure Ω := fun x hx t ht =>
    map_mem_closure (continuous_const_smul _) hx (fun z hz => hcone z hz t ht)
  have hbi : ∀ v : E, (∀ ξ ∈ D, inner ℝ ξ v = 0) → v ∈ closure Ω := by
    intro v hv
    by_contra hnot
    obtain ⟨f, u, hfu, huv⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hnot
    have hu : 0 < u := by simpa using hfu 0 h0
    have hneg : ∀ x ∈ closure Ω, f x ≤ 0 := by
      intro x hx
      by_contra hpos
      push Not at hpos
      have h := hfu _ (hsm x hx (u / f x) (div_pos hu hpos))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h
      exact lt_irrefl _ h
    set w : E := -(InnerProductSpace.toDual ℝ E).symm f with hw
    have hwi : ∀ z : E, inner ℝ w z = -f z := fun z => by simp [hw, inner_neg_left]
    have h := hv w (fun x hx => by rw [hwi]; linarith [hneg x hx])
    rw [hwi] at h
    linarith
  have hspan : (Submodule.span ℝ D)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    refine hpt v (hbi v fun ξ hξ => hv ξ (Submodule.subset_span hξ)) (hbi (-v) fun ξ hξ => ?_)
    rw [inner_neg_right, hv ξ (Submodule.subset_span hξ), neg_zero]
  obtain ⟨b, hbD, hbspan, hb⟩ := exists_linearIndependent ℝ D
  have hfin : b.Finite := hb.setFinite
  refine ⟨∑ e ∈ hfin.toFinset, e, fun x hx hx0 => ?_⟩
  rw [sum_inner]
  have hnn : ∀ e ∈ hfin.toFinset, 0 ≤ inner ℝ e x := fun e he => hbD (hfin.mem_toFinset.1 he) x hx
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) (fun heq => hx0 ?_)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 heq.symm
  have hperp : x ∈ (Submodule.span ℝ D)ᗮ := by
    rw [← hbspan, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem e he => exact hz e (hfin.mem_toFinset.2 he)
    | zero => simp
    | add a c _ _ ha hc => rw [inner_add_left, ha, hc, add_zero]
    | smul t a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [hspan] at hperp
  simpa using hperp

theorem openDualCone_bound (hΩ : OpenCone Ω) {x : E} (hx : x ∈ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ openDualCone Ω, δ * ‖ξ‖ ≤ inner ℝ ξ x := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.1.mem_nhds hx)
  refine ⟨r, hr, fun ξ hξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | h0
  · simp
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have hz : x - (r / ‖ξ‖) • ξ ∈ Ω := hball (by
    simp [dist_eq_norm, norm_smul, abs_of_pos hr, div_mul_cancel₀ _ hn.ne'])
  have h := hξ _ (subset_closure hz) (fun e => hΩ.2.2.2.1 (e ▸ hz))
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h
  have e : r / ‖ξ‖ * ‖ξ‖ ^ 2 = r * ‖ξ‖ := by field_simp
  linarith

theorem integrable_exp_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x => Real.exp (-(δ * ‖x‖))) μ := by
  set k : ℕ := Module.finrank ℝ F + 1 with hk
  have hdom := (integrable_one_add_norm (E := F) (μ := μ) (r := (k : ℝ)) (by simp [hk])).const_mul
    ((k.factorial : ℝ) * Real.exp δ / δ ^ k)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h := Real.pow_div_factorial_le_exp (δ * (1 + ‖x‖)) (by positivity) k
  rw [mul_pow, mul_add, mul_one, Real.exp_add, div_le_iff₀ (by positivity)] at h
  rw [Real.exp_neg, ← one_div, ← one_div, div_mul_div_comm, mul_one,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

theorem koszulVinberg_integrand_integrableOn (hΩ : OpenCone Ω) {x : E} (hx : x ∈ Ω) :
    IntegrableOn (fun y => Real.exp (-inner ℝ ((coord E).symm y) x)) ((coord E).symm ⁻¹' openDualCone Ω) := by
  obtain ⟨δ, hδ, hb⟩ := openDualCone_bound hΩ hx
  refine (integrable_exp_norm volume hδ).integrableOn.mono' (by fun_prop) ?_
  refine (ae_restrict_iff' ((openDualCone_isOpen hΩ).preimage (coord E).symm.continuous).measurableSet).2
    (ae_of_all _ fun y hy => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, neg_le_neg_iff]
  simpa using hb _ hy

theorem main (hΩ : OpenCone Ω) : StrictConvexOn ℝ Ω (kv Ω) := by
  refine ⟨hΩ.2.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  set S := (coord E).symm ⁻¹' openDualCone Ω with hS
  have hSopen : IsOpen S := (openDualCone_isOpen hΩ).preimage (coord E).symm.continuous
  set g : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun z η => Real.exp (-inner ℝ ((coord E).symm η) z) with hg
  have hm : a • x + b • y ∈ Ω := hΩ.2.1 hx hy ha.le hb.le hab
  have Ix : IntegrableOn (g x) S := koszulVinberg_integrand_integrableOn hΩ hx
  have Iy : IntegrableOn (g y) S := koszulVinberg_integrand_integrableOn hΩ hy
  have Im : IntegrableOn (g (a • x + b • y)) S := koszulVinberg_integrand_integrableOn hΩ hm
  set f := fun η => a * g x η + b * g y η - g (a • x + b • y) η with hf
  have hlin : ∀ η, g (a • x + b • y) η =
      Real.exp (a • (-inner ℝ ((coord E).symm η) x) + b • (-inner ℝ ((coord E).symm η) y)) := by
    intro η
    simp only [hg, inner_add_right, inner_smul_right, smul_eq_mul]
    congr 1
    ring
  have hnn : ∀ η, 0 ≤ f η := fun η => by
    have := convexOn_exp.2 (Set.mem_univ (-inner ℝ ((coord E).symm η) x))
      (Set.mem_univ (-inner ℝ ((coord E).symm η) y)) ha.le hb.le hab
    simp only [hf, hlin]
    simpa [hg] using this
  have hIab := (Ix.const_mul a).add (Iy.const_mul b)
  have If : IntegrableOn f S := hIab.sub Im
  have hpos : 0 < ∫ η in S, f η := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) If]
    set U := S ∩ {η | inner ℝ ((coord E).symm η) (x - y) ≠ 0} with hU
    have hUo : IsOpen U := hSopen.inter (isOpen_ne_fun (by fun_prop) continuous_const)
    have hUne : U.Nonempty := by
      obtain ⟨ξ, hξ⟩ := openDualCone_nonempty hΩ
      by_cases h : inner ℝ ξ (x - y) = 0
      · have ht : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • (x - y) ∈ openDualCone Ω :=
          (by fun_prop : Continuous fun t : ℝ => ξ + t • (x - y)).continuousAt.preimage_mem_nhds
            ((openDualCone_isOpen hΩ).mem_nhds (by simpa using hξ))
        obtain ⟨t, ht, ht0⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0)).exists
        refine ⟨coord E (ξ + t • (x - y)), by simpa [hS] using ht, ?_⟩
        simp only [Set.mem_ofPred_eq, LinearIsometryEquiv.symm_apply_apply, inner_add_left, real_inner_smul_left, h, zero_add]
        exact mul_ne_zero ht0 (inner_self_ne_zero.2 (sub_ne_zero.2 hxy))
      · exact ⟨coord E ξ, by simpa [hS] using hξ, by simpa using h⟩
    refine (hUo.measure_pos volume hUne).trans_le (measure_mono fun η hη => ⟨?_, hη.1⟩)
    have hne : -inner ℝ ((coord E).symm η) x ≠ -inner ℝ ((coord E).symm η) y := fun e => hη.2 (by
      rw [inner_sub_right]; linarith)
    have := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
    simp only [smul_eq_mul] at this
    have hl := hlin η
    simp only [smul_eq_mul] at hl
    exact (show 0 < f η by simp only [hf, hl]; simp only [hg]; linarith).ne'
  have e : ∫ η in S, f η = a * kv Ω x + b * kv Ω y - kv Ω (a • x + b • y) := by
    have e1 : ∫ η in S, f η = (∫ η in S, (a * g x η + b * g y η)) - ∫ η in S, g (a • x + b • y) η :=
      integral_sub hIab Im
    rw [e1, integral_add (Ix.const_mul a) (Iy.const_mul b), integral_const_mul, integral_const_mul]
    rfl
  simp only [smul_eq_mul]
  linarith

end ArtinGaloisProofs.KoecherVinbergStrictConvexity

theorem ArtinGalois.TFanR.koszulVinbergStrictConvex_holds : ArtinGalois.TFanR.KoszulVinbergStrictConvex := by
  unfold ArtinGalois.TFanR.KoszulVinbergStrictConvex
  intro E _ _ _ Ω hΩ
  exact ArtinGaloisProofs.KoecherVinbergStrictConvexity.main hΩ
