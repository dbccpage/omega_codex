import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace HodgeFormsPolarParts

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : AddSubgroup W}
  {c : Curve Λ}

private theorem form_add (v v' : W) : c.form (v + v') = fun P => c.form v P + c.form v' P := by
  funext P; simp [Curve.form]

private theorem form_smul (r : ℂ) (v : W) : c.form (r • v) = fun P => conj r * c.form v P := by
  funext P; simp [Curve.form, mul_comm]

private theorem chartCoeff_delBar_eq_dzBar (f : c.C → ℂ) (P : c.C) {z : ℂ} (hz : z ∈ (chartAt ℂ P).target) :
    c.rd 0 1 (c.delBar₂ 0 f) P z = dzBar (fun u => f (c.loc P u)) z := by
  have h := (Surf.param_loc P).pull_delBar (a := f) (p := 0) hz
  simpa [Surf.rd, Surf.pull_zero] using h

private theorem chartCoeff_sub_conj_form (β : c.C → ℂ) (w : W) (P : c.C) (z : ℂ) :
    c.rd 0 1 (fun Q => β Q - conj (c.form w Q)) P z =
      c.rd 0 1 β P z - conj (c.rd 1 0 (c.form w) P z) := by
  simp [Surf.rd, Surf.pull, sub_mul]

private theorem eventually_chartCoeff_eq_zero {T : Finset c.C} {m : ℂ → ℂ} {a β : c.C → ℂ} {P : c.C}
    (hm : MeromorphicAt m (c.pt P)) (haP : c.rd 0 0 a P =ᶠ[𝓝[≠] c.pt P] m)
    (hβ : c.SmoothAt 0 1 β P) (hab : ∀ Q ∉ T, c.delBar₂ 0 a Q = β Q) :
    ∀ᶠ z in 𝓝 (c.pt P), c.rd 0 1 β P z = 0 := by
  have hT : ∀ᶠ Q in 𝓝[≠] P, Q ∉ T := by
    have h1 : ((↑T \ {P} : Set c.C))ᶜ ∈ 𝓝 P :=
      ((T.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with Q h1 h2
    simp_all
  have hz : ∀ᶠ z in 𝓝[≠] c.pt P, β (c.loc P z) = 0 := by
    have hloc : Tendsto (c.loc P) (𝓝[≠] c.pt P) (𝓝[≠] P) := (Surf.map_loc_nhdsNE P).le
    have hloc' : ∀ᶠ z in 𝓝[≠] c.pt P, c.rd 0 0 a P =ᶠ[𝓝 z] m := by
      filter_upwards [eventually_eventually_nhdsWithin.mpr haP, self_mem_nhdsWithin] with z h1 h2
      rwa [isOpen_compl_singleton.nhdsWithin_eq h2] at h1
    filter_upwards [hloc.eventually hT, hloc', hm.eventually_analyticAt,
      nhdsWithin_le_nhds ((chartAt ℂ P).open_target.mem_nhds (Surf.pt_mem P))] with z h1 h2 h3 h4
    have h5 := chartCoeff_delBar_eq_dzBar a P h4
    rw [Surf.chartCoeff_type_zero_zero] at h2
    rw [dzBar_congr h2, dzBar_eq_zero_of_holomorphic h3.differentiableAt] at h5
    have hj := (Surf.param_loc P).jac_ne h4
    rw [← hab _ h1]
    simpa [Surf.rd, Surf.pull, hj] using h5
  have h0 : ∀ᶠ Q in 𝓝[≠] P, β Q = 0 := by
    have h : ∀ᶠ Q in map (c.loc P) (𝓝[≠] c.pt P), β Q = 0 := hz
    rwa [Surf.map_loc_nhdsNE] at h
  have hP0 : β P = 0 :=
    (hβ.surfaceContDiffAt_of_smoothAt 0).eq_of_frequently Surf.SurfaceContDiffAt.zero (h0.frequently.filter_mono nhdsWithin_le_nhds)
  have h00 : ∀ᶠ Q in 𝓝 P, β Q = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp h0] with Q hQ
    by_cases e : Q = P
    · rw [e, hP0]
    · exact hQ e
  have hloc : Tendsto (c.loc P) (𝓝 (c.pt P)) (𝓝 P) := (Surf.map_loc_nhds P).le
  filter_upwards [hloc.eventually h00] with z hz
  simp [Surf.rd, Surf.pull, hz]

variable [FiniteDimensional ℂ W]

private theorem eventually_dzBar_inner (P : c.C) (w : W) :
    ∀ᶠ z in 𝓝 (c.pt P), DifferentiableAt ℝ (fun z => ⟪c.lf P z, w⟫_ℂ) z ∧
      dzBar (fun z => ⟪c.lf P z, w⟫_ℂ) z = conj ⟪w, deriv (c.lf P) z⟫_ℂ := by
  filter_upwards [(c.an P).eventually_analyticAt] with z hz
  have hg : HasDerivAt (fun u => ⟪w, c.lf P u⟫_ℂ) ⟪w, deriv (c.lf P) z⟫_ℂ z := by
    simpa [Function.comp_def] using
      (innerSL ℂ w).hasFDerivAt.comp_hasDerivAt z hz.differentiableAt.hasDerivAt
  have e : (fun u => ⟪c.lf P u, w⟫_ℂ) = fun u => conj ⟪w, c.lf P u⟫_ℂ := by
    funext u; rw [inner_conj_symm]
  rw [e, dzBar_conj, dz_eq_deriv_of_holomorphic hg.differentiableAt, hg.deriv]
  refine ⟨?_, rfl⟩
  simpa [Function.comp_def] using
    Complex.conjCLE.differentiableAt.comp z (hg.differentiableAt.restrictScalars ℝ)

variable [DiscreteTopology Λ] [UptoAbel]

private theorem surfaceContDiffAt_form (v : W) (P : c.C) : c.SurfaceContDiffAt 0 1 0 (c.form v) P :=
  (c.form_hol v P).smoothAt.surfaceContDiffAt_of_smoothAt 0

private theorem intble_form_mul {β : c.C → ℂ} (hβ : ∀ P, c.SurfaceContDiffAt 0 0 1 β P) (v : W) :
    c.AreaIntegrable fun P => c.form v P * β P := by
  apply Surf.areaIntegrable_of_surfaceContDiffAt
  intro P
  simpa using (surfaceContDiffAt_form v P).mul (hβ P)

private theorem project {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K)
    {β : c.C → ℂ} (hβ : ∀ P, c.SurfaceContDiffAt 0 0 1 β P) :
    ∃ w ∈ K, ∀ b, (∀ P, c.HolAt 1 b P) →
      c.int (fun P => b P * (β P - conj (c.form w P))) = 0 := by
  let ℓ : K →ₗ[ℂ] ℂ :=
    { toFun := fun v => conj (c.int fun P => c.form (v : W) P * β P)
      map_add' := fun v v' => by
        simp only [Submodule.coe_add, form_add, add_mul]
        rw [Surf.int_add (intble_form_mul hβ _) (intble_form_mul hβ _), map_add]
      map_smul' := fun r v => by
        simp only [Submodule.coe_smul, form_smul, mul_assoc, Surf.int_const_mul, map_mul,
          conj_conj, RingHom.id_apply, smul_eq_mul] }
  let w₀ : K := (InnerProductSpace.toDual ℂ K).symm (LinearMap.toContinuousLinearMap ℓ)
  refine ⟨w₀, w₀.2, fun b hb => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hf b hb
  have key : (c.int fun P => c.form v P * β P) = ⟪v, (w₀ : W)⟫_ℂ := by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := (⟨v, hv⟩ : K))
      (y := LinearMap.toContinuousLinearMap ℓ)
    rw [← inner_conj_symm]
    change _ = conj ⟪(w₀ : W), ((⟨v, hv⟩ : K) : W)⟫_ℂ
    rw [← Submodule.coe_inner, h]
    simp [ℓ]
  have hc : ∀ P, c.SurfaceContDiffAt 0 0 1 (fun Q => conj (c.form (w₀ : W) Q)) P := fun P =>
    (surfaceContDiffAt_form _ P).conj
  simp only [mul_sub]
  rw [Surf.int_sub (intble_form_mul hβ v) (intble_form_mul hc v), key]
  have hg := hm v w₀
  simp only [Curve.gram, K.starProjection_eq_self_iff.mpr w₀.2] at hg
  rw [hg, sub_self]

private theorem poisson {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K)
    (hr : c.HasEnoughFunctions) (h1 : c.MLForm) (h2 : c.Dbar) : c.Poisson := by
  intro ν hν h0
  obtain ⟨a, ha, hda⟩ := hr.exists_delBar_eq_of_integral_eq_zero h1 hν h0
  obtain ⟨w, -, hw⟩ := project hf hm (β := fun P => conj (a P)) fun P => ((ha P).conj).surfaceContDiffAt_of_smoothAt 0
  have hs : ∀ P, c.SmoothAt 0 1 (fun Q => conj (a Q) - conj (c.form w Q)) P := fun P =>
    (ha P).conj.sub (c.form_hol w P).smoothAt.conj
  obtain ⟨u, hu, hdu⟩ := h2 _ hs hw
  refine ⟨fun P => conj (u P), fun P => (hu P).conj, ?_⟩
  have hdel : c.del 0 (fun P => conj (u P)) = fun P => a P - c.form w P := by
    funext P
    rw [Surf.del_conj, hdu]
    simp
  funext P
  have e : (fun Q => a Q - c.form w Q) = fun Q => a Q + (-1) * c.form w Q := by
    funext Q; ring
  simp only [Surf.lap, hdel]
  rw [e, Surf.delBar_add ((ha P).surfaceContDiffAt_of_smoothAt 1) (((c.form_hol w P).smoothAt.surfaceContDiffAt_of_smoothAt 1).const_mul _),
    Surf.delBar_const_mul, (c.form_hol w P).delBar_eq_zero_of_holAt, hda]
  ring

private theorem eventually_dzBar_solution {β v : c.C → ℂ} {w : W} {P : c.C} (hv : c.SmoothAt 0 0 v P)
    (hdv : c.delBar₂ 0 v = fun Q => β Q - conj (c.form w Q)) :
    ∀ᶠ z in 𝓝 (c.pt P), DifferentiableAt ℝ (fun u => v (c.loc P u)) z ∧
      dzBar (fun u => v (c.loc P u)) z = c.rd 0 1 β P z - conj ⟪w, deriv (c.lf P) z⟫_ℂ := by
  have hv' : ∀ᶠ z in 𝓝 (c.pt P), ContDiffAt ℝ ∞ (c.rd 0 0 v P) z := hv
  filter_upwards [hv', c.curve_chartCoeff_form w P,
    (chartAt ℂ P).open_target.mem_nhds (Surf.pt_mem P)] with z h1 h2 h3
  refine ⟨?_, ?_⟩
  · rw [Surf.chartCoeff_type_zero_zero] at h1
    exact h1.differentiableAt (by simp)
  · rw [← chartCoeff_delBar_eq_dzBar v P h3, hdv, chartCoeff_sub_conj_form, h2]

private theorem mittag {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K)
    (h2 : c.Dbar) : c.Mittag K := by
  intro T m hmer
  obtain ⟨a, β, haT, haP, hβ, hab⟩ := Surf.exists_polar (S := c.toSurf) (p := 0) hmer
  obtain ⟨w, hwK, hw⟩ := project hf hm fun P => (hβ P).surfaceContDiffAt_of_smoothAt 0
  have hs : ∀ P, c.SmoothAt 0 1 (fun Q => β Q - conj (c.form w Q)) P := fun P =>
    (hβ P).sub (c.form_hol w P).smoothAt.conj
  obtain ⟨v, hv, hdv⟩ := h2 _ hs hw
  refine ⟨fun P => a P - v P, w, hwK, fun P => ?_⟩
  have hV := eventually_dzBar_solution (hv P) hdv
  have hI := eventually_dzBar_inner P w
  by_cases hP : P ∈ T
  · have hβ0 := eventually_chartCoeff_eq_zero (hmer P hP) (haP P hP) (hβ P) hab
    refine ⟨fun z => (-1) * v (c.loc P z) - ⟪c.lf P z, w⟫_ℂ, analyticAt_of_dzBar_eq_zero ?_,
      fun _ => ?_, fun h => absurd hP h⟩
    · filter_upwards [hV, hI, hβ0] with z h1 h3 h4
      refine ⟨(h1.1.const_mul _).sub h3.1, ?_⟩
      rw [dzBar_sub (h1.1.const_mul _) h3.1, dzBar_const_mul, h1.2, h3.2, h4]
      ring
    · filter_upwards [haP P hP] with z hz
      simp only [Surf.chartCoeff_type_zero_zero] at hz
      show a (c.loc P z) - v (c.loc P z) =
        m P z + ((-1) * v (c.loc P z) - ⟪c.lf P z, w⟫_ℂ) + ⟪c.lf P z, w⟫_ℂ
      rw [hz]
      ring
  · have hloc : Tendsto (c.loc P) (𝓝 (c.pt P)) (𝓝 P) := (Surf.map_loc_nhds P).le
    have hnT : ∀ᶠ z in 𝓝 (c.pt P), c.loc P z ∉ T :=
      hloc.eventually ((T.finite_toSet.isClosed.isOpen_compl).mem_nhds (by simpa using hP))
    have ha' : ∀ᶠ z in 𝓝 (c.pt P), ContDiffAt ℝ ∞ (c.rd 0 0 a P) z := haT P hP
    refine ⟨fun z => a (c.loc P z) - v (c.loc P z) - ⟪c.lf P z, w⟫_ℂ, analyticAt_of_dzBar_eq_zero ?_,
      fun h => absurd h hP, fun _ => Eventually.of_forall fun z => by simp⟩
    filter_upwards [hV, hI, ha', hnT,
      (chartAt ℂ P).open_target.mem_nhds (Surf.pt_mem P)] with z h1 h3 h4 h5 h6
    rw [Surf.chartCoeff_type_zero_zero] at h4
    have hda := h4.differentiableAt (by simp)
    have e : dzBar (fun u => a (c.loc P u)) z = c.rd 0 1 β P z := by
      rw [← chartCoeff_delBar_eq_dzBar a P h6]
      simp only [Surf.rd, Surf.pull, hab _ h5]
    have hd2 : DifferentiableAt ℝ (fun u => a (c.loc P u) - v (c.loc P u)) z := hda.sub h1.1
    refine ⟨hd2.sub h3.1, ?_⟩
    rw [dzBar_sub hd2 h3.1, dzBar_sub hda h1.1, e, h1.2, h3.2]
    ring

end HodgeFormsPolarParts

open HodgeFormsPolarParts in
theorem curveHodgeLemmas_holds : CurveHodgeLemmasOf := by
  intro _
  exact ⟨fun hf hm _ hβ => project hf hm hβ, fun hf hm hr h1 h2 => poisson hf hm hr h1 h2,
    fun hf hm h2 => mittag hf hm h2⟩

end AbcNumberFields.Torelli
