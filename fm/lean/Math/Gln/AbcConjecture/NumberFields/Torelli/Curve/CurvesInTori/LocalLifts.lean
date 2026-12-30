import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
open Complex Set Filter
open scoped Manifold Topology InnerProductSpace ComplexConjugate ContDiff

namespace AbcNumberFields.Torelli

namespace TorusMapLocalLifts

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]

omit [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma eventually_eq_self_of_mem {g : ℂ → W} {z : ℂ} (hg : ContinuousAt g z)
    (hΛ : ∀ᶠ w in 𝓝 z, g w ∈ Λ) : ∀ᶠ w in 𝓝 z, g w = g z := by
  obtain ⟨U, hU, hU0⟩ := isOpen_induced_iff.mp (isOpen_discrete ({0} : Set Λ))
  have h0 : (0 : W) ∈ U := by
    have : (0 : Λ) ∈ Subtype.val ⁻¹' U := by rw [hU0]; rfl
    simpa using this
  have hz : g z ∈ Λ := hΛ.self_of_nhds
  have ht : Tendsto (fun w => g w - g z) (𝓝 z) (𝓝 0) := by
    simpa using hg.tendsto.sub_const (g z)
  filter_upwards [hΛ, ht (hU.mem_nhds h0)] with w hw hwU
  have hmem : (⟨g w - g z, Λ.sub_mem hw hz⟩ : Λ) ∈ Subtype.val ⁻¹' U := hwU
  rw [hU0, Set.mem_singleton_iff] at hmem
  exact sub_eq_zero.mp (congrArg Subtype.val hmem)

private lemma differentiableAt_chartAt_comp_loc (S : Surf) {P Q : S.C} {z : ℂ}
    (hz : z ∈ (chartAt ℂ P).target) (hQ : S.loc P z ∈ (chartAt ℂ Q).source) :
    DifferentiableAt ℂ (chartAt ℂ Q ∘ S.loc P) z := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (S.loc P) z :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := P)).contMDiffAt
      ((chartAt ℂ P).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ Q) (S.loc P z) :=
    ((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := Q)).contMDiffAt
      ((chartAt ℂ Q).open_source.mem_nhds hQ)).mdifferentiableAt (by simp)
  exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp z h1)

private lemma deriv_localLift_eventually_eq (c : Curve Λ) (P : c.C) :
    ∀ᶠ z in 𝓝 (c.pt P), deriv (c.lf P) z = c.jac (c.loc P) z • c.vel (c.loc P z) := by
  have hT : (chartAt ℂ P).target ∈ 𝓝 (c.pt P) :=
    (chartAt ℂ P).open_target.mem_nhds (mem_chart_target ℂ P)
  filter_upwards [(c.an P).eventually_analyticAt, (c.glue P).eventually_nhds, hT] with z hzA hzG hzT
  have hQs : c.loc P z ∈ (chartAt ℂ (c.loc P z)).source := mem_chart_source ℂ _
  have hφ : DifferentiableAt ℂ (chartAt ℂ (c.loc P z) ∘ c.loc P) z :=
    differentiableAt_chartAt_comp_loc c.toSurf hzT hQs
  have hlocc : ContinuousAt (c.loc P) z := (chartAt ℂ P).continuousAt_symm hzT
  have hsrc : ∀ᶠ w in 𝓝 z, c.loc P w ∈ (chartAt ℂ (c.loc P z)).source :=
    hlocc.preimage_mem_nhds ((chartAt ℂ (c.loc P z)).open_source.mem_nhds hQs)
  have hGQ := hφ.continuousAt.tendsto.eventually (c.glue (c.loc P z))
  have hAQ : AnalyticAt ℂ (c.lf (c.loc P z)) ((chartAt ℂ (c.loc P z) ∘ c.loc P) z) :=
    c.an (c.loc P z)
  have hgc : ContinuousAt
      (fun w => c.lf P w - c.lf (c.loc P z) ((chartAt ℂ (c.loc P z) ∘ c.loc P) w)) z :=
    hzA.continuousAt.sub (hAQ.continuousAt.comp hφ.continuousAt)
  have hgΛ : ∀ᶠ w in 𝓝 z,
      c.lf P w - c.lf (c.loc P z) ((chartAt ℂ (c.loc P z) ∘ c.loc P) w) ∈ Λ := by
    filter_upwards [hzG, hGQ, hsrc] with w h1 h2 h3
    have e : c.loc (c.loc P z) ((chartAt ℂ (c.loc P z) ∘ c.loc P) w) = c.loc P w :=
      (chartAt ℂ (c.loc P z)).left_inv h3
    rw [e] at h2
    simpa using Λ.sub_mem h1 h2
  have hloc := eventually_eq_self_of_mem hgc hgΛ
  have hd := (hAQ.differentiableAt.hasDerivAt.scomp z hφ.hasDerivAt).add_const
    (c.lf P z - c.lf (c.loc P z) ((chartAt ℂ (c.loc P z) ∘ c.loc P) z))
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hloc] with w hw
  rw [← hw]
  simp

private lemma localLift_near (c : Curve Λ) (P : c.C) :
    ∀ᶠ z in 𝓝 (c.pt P), c.lf P z - c.x (c.loc P z) ∈ Λ ∧
      deriv (c.lf P) z = c.jac (c.loc P) z • c.vel (c.loc P z) :=
  (c.glue P).and (deriv_localLift_eventually_eq c P)

private lemma chartCoeff_form (c : Curve Λ) (w : W) (P : c.C) :
    c.rd 1 0 (c.form w) P =ᶠ[𝓝 (c.pt P)] fun z => ⟪w, deriv (c.lf P) z⟫_ℂ := by
  filter_upwards [deriv_localLift_eventually_eq c P] with z hz
  rw [hz, inner_smul_right]
  simp [Surf.rd, Surf.pull, Curve.form, mul_comm]

private lemma form_hol (c : Curve Λ) (w : W) (P : c.C) : c.HolAt 1 (c.form w) P := by
  have h : AnalyticAt ℂ (fun z => ⟪w, deriv (c.lf P) z⟫_ℂ) (c.pt P) :=
    ((innerSL ℂ w).analyticAt _).comp (c.an P).deriv
  exact h.congr (chartCoeff_form c w P).symm

private lemma mu_smooth (c : Curve Λ) (P : c.C) : c.SmoothAt 1 1 c.mu P := by
  filter_upwards [(c.an P).eventually_analyticAt, (deriv_localLift_eventually_eq c P).eventually_nhds]
    with z hz hzd
  have heq : c.rd 1 1 c.mu P =ᶠ[𝓝 z] fun u => ((‖deriv (c.lf P) u‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hzd] with u hu
    rw [hu, norm_smul]
    simp only [Surf.rd, Surf.pull, Curve.mu, zpow_one]
    rw [mul_assoc, mul_conj, normSq_eq_norm_sq]
    push_cast
    ring
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have h1 : ContDiffAt ℝ ∞ (deriv (c.lf P)) z := hz.deriv.contDiffAt.restrict_scalars ℝ
  have h2 := ofRealCLM.contDiff.contDiffAt.comp z ((contDiff_norm_sq ℂ).contDiffAt.comp z h1)
  simpa [Function.comp_def] using h2

omit [FiniteDimensional ℂ W] [DiscreteTopology Λ] in
private lemma continuous_mk (c : Curve Λ) : Continuous fun P => (c.x P : W ⧸ Λ) := by
  refine continuous_iff_continuousAt.mpr fun P => ?_
  have hc : ContinuousAt (chartAt ℂ P) P := (chartAt ℂ P).continuousAt (mem_chart_source ℂ P)
  have h1 : ContinuousAt (fun Q => ((c.lf P (chartAt ℂ P Q) : W) : W ⧸ Λ)) P :=
    QuotientAddGroup.continuous_mk.continuousAt.comp
      (ContinuousAt.comp (g := c.lf P) (f := chartAt ℂ P) (c.an P).continuousAt hc)
  refine h1.congr ?_
  filter_upwards [hc.tendsto.eventually (c.glue P),
    (chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P)] with Q hQ hs
  have e : c.loc P (chartAt ℂ P Q) = Q := (chartAt ℂ P).left_inv hs
  rw [e] at hQ
  exact QuotientAddGroup.eq_iff_sub_mem.mpr hQ

omit [FiniteDimensional ℂ W] in
private lemma isClosed_image (c : Curve Λ) : IsClosed c.image := by
  have hK : IsCompact (range fun P => (c.x P : W ⧸ Λ)) := isCompact_range (continuous_mk c)
  have he : c.image = (QuotientAddGroup.mk : W → W ⧸ Λ) ⁻¹' range fun P => (c.x P : W ⧸ Λ) := by
    ext y
    simp only [Curve.image, mem_ofPred_eq, mem_preimage, mem_range]
    refine exists_congr fun P => ?_
    rw [QuotientAddGroup.eq_iff_sub_mem, ← Λ.neg_mem_iff, neg_sub]
  rw [he]
  exact hK.isClosed.preimage QuotientAddGroup.continuous_mk

end TorusMapLocalLifts

open TorusMapLocalLifts in
theorem curveLocalLiftLemmas_holds : CurveLocalLiftLemmasOf := fun {_} =>
  ⟨fun c P => localLift_near c P, fun c w P => chartCoeff_form c w P, fun c w P => form_hol c w P,
    fun c P => mu_smooth c P, fun c => continuous_mk c, fun c => isClosed_image c⟩

end AbcNumberFields.Torelli
