import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped Topology InnerProductSpace

namespace TorusCurveLifts

variable {W : Type} [NormedAddCommGroup W] {Λ : AddSubgroup W}

private lemma const_of_eventually {X Y : Type} [TopologicalSpace X] {B : Set X} (hB : IsPreconnected B)
    {f : X → Y} (hf : ∀ u ∈ B, ∀ᶠ v in 𝓝 u, f v = f u) {u v : X} (hu : u ∈ B) (hv : v ∈ B) :
    f u = f v := by
  have hl : IsLocallyConstant fun w : B => f w :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun w =>
      (continuous_subtype_val.tendsto w).eventually (hf w w.2)
  have := isPreconnected_iff_preconnectedSpace.1 hB
  exact hl.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨v, hv⟩

private lemma eventually_eq_of_mem [DiscreteTopology Λ] {g : ℂ → W} {z : ℂ}
    (hg : ∀ᶠ u in 𝓝 z, ContinuousAt g u ∧ g u ∈ Λ) : ∀ᶠ u in 𝓝 z, g u = g z := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hg
  have hd : IsDiscrete (Λ : Set W) := isDiscrete_iff_discreteTopology.2 ‹DiscreteTopology Λ›
  filter_upwards [Metric.ball_mem_nhds z hε] with u hu
  exact (convex_ball z ε).isPreconnected.constant_of_mapsTo hd
    (fun v hv => (hb v hv).1.continuousWithinAt) (fun v hv => (hb v hv).2) hu (mem_ball_self hε)

variable [InnerProductSpace ℂ W]

private lemma abelJacobi_add (c : Curve Λ) (D E : c.C →₀ ℤ) : c.aj (D + E) = c.aj D + c.aj E := by
  unfold Curve.aj
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)

private lemma abelJacobi_divisorOfMultiset (c : Curve Λ) (T : Multiset c.C) : c.aj (divisorOfMultiset T) = c.sum T := by
  induction T using Multiset.induction_on with
  | empty => simp [divisorOfMultiset, Curve.aj, Curve.sum]
  | cons a T ih =>
    have e : divisorOfMultiset (a ::ₘ T) = Finsupp.single a 1 + divisorOfMultiset T := by simp [divisorOfMultiset]
    rw [e, abelJacobi_add, ih]
    simp [Curve.aj, Curve.sum, Finsupp.sum_single_index]

private lemma velocity_push (c : Curve Λ) {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    (Λ' : AddSubgroup W') (T : W →L[ℂ] W') (h : ∀ l ∈ Λ, T l ∈ Λ') (e : W') (P : c.C) :
    (c.push Λ' T h e).vel P = T (c.vel P) := by
  show deriv (fun z => T (c.lf P z) + e) (c.pt P) = T (deriv (c.lf P) (c.pt P))
  rw [deriv_add_const]
  exact (T.hasFDerivAt.comp_hasDerivAt _ (c.an P).differentiableAt.hasDerivAt).deriv

variable [FiniteDimensional ℂ W] [DiscreteTopology Λ] [UptoNear]

private lemma local_lift (c : Curve Λ) {ψ : ℂ → c.C} {U : Set ℂ} {z : ℂ} (h : c.Param ψ U)
    (hz : z ∈ U) :
    AnalyticAt ℂ (fun u => c.lf (ψ z) (chartAt ℂ (ψ z) (ψ u))) z ∧
    ∀ᶠ u in 𝓝 z, c.lf (ψ z) (chartAt ℂ (ψ z) (ψ u)) - c.x (ψ u) ∈ Λ := by
  have hφ : AnalyticAt ℂ (chartAt ℂ (ψ z) ∘ ψ) z := h.an z hz
  have h0 : (chartAt ℂ (ψ z) ∘ ψ) z = c.pt (ψ z) := rfl
  refine ⟨?_, ?_⟩
  · have ha := c.an (ψ z)
    rw [← h0] at ha
    exact ha.comp hφ
  · have ht : Tendsto (chartAt ℂ (ψ z) ∘ ψ) (𝓝 z) (𝓝 (c.pt (ψ z))) := h0 ▸ hφ.continuousAt.tendsto
    filter_upwards [ht.eventually (c.curve_localLift_near (ψ z)),
      Surf.basic_ev_src h hz (ψ z) (mem_chart_source ℂ _)] with u hu hs
    have e : c.loc (ψ z) (chartAt ℂ (ψ z) (ψ u)) = ψ u := (chartAt ℂ (ψ z)).left_inv hs.2
    have := hu.1
    simp only [Function.comp_apply, e] at this
    exact this

private lemma lift_analytic (c : Curve Λ) {ψ : ℂ → c.C} {U : Set ℂ} {z : ℂ} (h : c.Param ψ U)
    (hz : z ∈ U) {y : ℂ → W} (hy : ∀ᶠ u in 𝓝 z, ContinuousAt y u ∧ y u - c.x (ψ u) ∈ Λ) :
    AnalyticAt ℂ y z ∧ deriv y z = c.jac ψ z • c.vel (ψ z) := by
  obtain ⟨ha, hl⟩ := local_lift c h hz
  have hc : ∀ᶠ u in 𝓝 z, ContinuousAt (fun u => y u - c.lf (ψ z) (chartAt ℂ (ψ z) (ψ u))) u ∧
      y u - c.lf (ψ z) (chartAt ℂ (ψ z) (ψ u)) ∈ Λ := by
    filter_upwards [hy, hl, ha.eventually_analyticAt] with u h1 h2 h3
    refine ⟨h1.1.sub h3.continuousAt, ?_⟩
    have := Λ.sub_mem h1.2 h2
    rwa [sub_sub_sub_cancel_right] at this
  have he : y =ᶠ[𝓝 z] fun u => c.lf (ψ z) (chartAt ℂ (ψ z) (ψ u)) +
      (y z - c.lf (ψ z) (chartAt ℂ (ψ z) (ψ z))) := by
    filter_upwards [eventually_eq_of_mem hc] with u hu
    rw [← hu]
    abel
  refine ⟨(ha.add analyticAt_const).congr he.symm, ?_⟩
  rw [he.deriv_eq, deriv_add_const]
  have hφ : AnalyticAt ℂ (chartAt ℂ (ψ z) ∘ ψ) z := h.an z hz
  have hd : HasDerivAt (c.lf (ψ z)) (c.vel (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) :=
    (c.an (ψ z)).differentiableAt.hasDerivAt
  exact (hd.scomp z hφ.differentiableAt.hasDerivAt).deriv

private lemma exists_lift (c : Curve Λ) {ψ : ℂ → c.C} {z : ℂ} {r : ℝ} (h : c.Param ψ (ball z r)) :
    ∃ y : ℂ → W, y z = c.x (ψ z) ∧ ∀ u ∈ ball z r,
    AnalyticAt ℂ y u ∧ y u - c.x (ψ u) ∈ Λ ∧ deriv y u = c.jac ψ u • c.vel (ψ u) := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have key : ∀ u ∈ ball z r, ∃ m : ℂ → W, AnalyticAt ℂ m u ∧
      ∀ᶠ v in 𝓝 u, m v - c.x (ψ v) ∈ Λ ∧ HasDerivAt m (c.jac ψ v • c.vel (ψ v)) v := by
    intro u hu
    obtain ⟨ha, hl⟩ := local_lift c h hu
    refine ⟨_, ha, ?_⟩
    have hq : ∀ᶠ v in 𝓝 u, ContinuousAt (fun w => c.lf (ψ u) (chartAt ℂ (ψ u) (ψ w))) v ∧
        c.lf (ψ u) (chartAt ℂ (ψ u) (ψ v)) - c.x (ψ v) ∈ Λ := by
      filter_upwards [ha.eventually_analyticAt, hl] with v h1 h2
      exact ⟨h1.continuousAt, h2⟩
    filter_upwards [hq.eventually_nhds, ha.eventually_analyticAt, hl,
      h.isOpen.mem_nhds hu] with v h1 h2 h3 h4
    refine ⟨h3, ?_⟩
    rw [← (lift_analytic c h h4 h1).2]
    exact h2.differentiableAt.hasDerivAt
  have hF : DifferentiableOn ℂ (fun v => c.jac ψ v • c.vel (ψ v)) (ball z r) := by
    intro u hu
    obtain ⟨m, ha, hm⟩ := key u hu
    have he : (fun v => c.jac ψ v • c.vel (ψ v)) =ᶠ[𝓝 u] deriv m := by
      filter_upwards [hm] with v hv
      exact hv.2.deriv.symm
    exact (ha.deriv.congr he.symm).differentiableAt.differentiableWithinAt
  obtain ⟨G, hG0, hG⟩ := hF.isExactOn_ball.with_val_at z (c.x (ψ z))
  have hGd : DifferentiableOn ℂ G (ball z r) := fun v hv => (hG v hv).differentiableAt.differentiableWithinAt
  have hloc : ∀ u ∈ ball z r, ∀ᶠ v in 𝓝 u,
      (QuotientAddGroup.mk (G v - c.x (ψ v)) : W ⧸ Λ) = QuotientAddGroup.mk (G u - c.x (ψ u)) := by
    intro u hu
    obtain ⟨m, -, hm⟩ := key u hu
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hm.and (isOpen_ball.mem_nhds hu))
    filter_upwards [Metric.ball_mem_nhds u hε] with v hv
    have hdiff : DifferentiableOn ℂ (fun w => G w - m w) (ball u ε) := fun w hw =>
      ((hG w (hb w hw).2).sub (hb w hw).1.2).differentiableAt.differentiableWithinAt
    have hder : EqOn (deriv fun w => G w - m w) 0 (ball u ε) := fun w hw =>
      ((hG w (hb w hw).2).sub (hb w hw).1.2).deriv.trans (sub_self _)
    have hcst : G v - m v = G u - m u :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u ε).isPreconnected hdiff hder hv
        (mem_ball_self hε)
    have e : G v = G u - m u + m v := by rw [← hcst]; abel
    rw [QuotientAddGroup.eq]
    have hmem := Λ.sub_mem (hb u (mem_ball_self hε)).1.1 (hb v hv).1.1
    convert hmem using 1
    rw [e]
    abel
  refine ⟨G, hG0, fun u hu => ⟨hGd.analyticAt (isOpen_ball.mem_nhds hu), ?_, (hG u hu).deriv⟩⟩
  have hq := const_of_eventually (convex_ball z r).isPreconnected hloc hu
    (mem_ball_self (pos_of_mem_ball hu))
  rw [hG0, sub_self, QuotientAddGroup.mk_zero] at hq
  exact (QuotientAddGroup.eq_zero_iff _).1 hq

private lemma chartCoeff_periodic (c : Curve Λ) {f : W → ℂ} (hf : ∀ l ∈ Λ, ∀ y, f (y + l) = f y)
    (P : c.C) : c.rd 0 0 (fun Q => f (c.x Q)) P =ᶠ[𝓝 (c.pt P)] fun z => f (c.lf P z) := by
  filter_upwards [c.curve_localLift_near P] with w hw
  simp only [Surf.chartCoeff_type_zero_zero]
  have := hf _ hw.1 (c.x (c.loc P w))
  rw [add_sub_cancel] at this
  exact this.symm

private lemma sub_mem_of_velocity_eq_zero (c : Curve Λ) (h : ∀ P, c.vel P = 0) (P Q : c.C) : c.x P - c.x Q ∈ Λ := by
  have hloc : ∀ P : c.C, ∀ᶠ Q in 𝓝 P, (c.x Q : W ⧸ Λ) = c.x P := by
    intro P
    rw [← Surf.map_loc_nhds]
    refine Filter.eventually_map.2 ?_
    have hd : ∀ᶠ w in 𝓝 (c.pt P), DifferentiableAt ℂ (c.lf P) w ∧ deriv (c.lf P) w = 0 := by
      filter_upwards [(c.an P).eventually_analyticAt, c.curve_localLift_near P] with w h1 h2
      exact ⟨h1.differentiableAt, by rw [h2.2, h, smul_zero]⟩
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and (c.curve_localLift_near P))
    filter_upwards [Metric.ball_mem_nhds _ hε] with w hw
    have hc : c.lf P w = c.lf P (c.pt P) :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ ε).isPreconnected
        (fun v hv => (hb v hv).1.1.differentiableWithinAt) (fun v hv => (hb v hv).1.2) hw
        (mem_ball_self hε)
    have hmem := (hb w hw).2.1
    rw [hc] at hmem
    rw [QuotientAddGroup.eq]
    convert hmem using 1
    simp only [Curve.x]
    abel
  have e := const_of_eventually (f := fun Q => (c.x Q : W ⧸ Λ)) isPreconnected_univ
    (fun u _ => hloc u) (mem_univ Q) (mem_univ P)
  have := QuotientAddGroup.eq.1 e
  rwa [neg_add_eq_sub] at this

end TorusCurveLifts

theorem curveLiftLemmas_holds : CurveLiftLemmasOf := by
  intro _
  exact ⟨TorusCurveLifts.lift_analytic, TorusCurveLifts.exists_lift, TorusCurveLifts.chartCoeff_periodic, TorusCurveLifts.velocity_push,
    TorusCurveLifts.sub_mem_of_velocity_eq_zero, TorusCurveLifts.abelJacobi_divisorOfMultiset, TorusCurveLifts.abelJacobi_add⟩

end AbcNumberFields.Torelli
