import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part05

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions
open Filter Topology HilbertEigenformVarieties

theorem additiveDifferentiableLiftLinear_holds : AdditiveDifferentiableLiftLinear := by
  intro g Λ _ a R h
  obtain ⟨d0, a0⟩ := h.self_of_nhds
  rw [map_zero] at a0
  have hV : ∀ᶠ z in 𝓝 (0 : TorusAmbientSpace g), z ∈ Λ → z = 0 := by
    obtain ⟨U, hU, e⟩ := (mem_nhds_subtype (Λ : Set (TorusAmbientSpace g)) ⟨0, Λ.zero_mem⟩ {⟨0, Λ.zero_mem⟩}).1 ((isOpen_discrete (α := Λ) _).mem_nhds rfl)
    exact mem_of_superset hU fun z hz m => congrArg Subtype.val (e (a := ⟨z, m⟩) hz)
  have t0 : Tendsto (fun q : TorusAmbientSpace g × TorusAmbientSpace g => q.1 + q.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    simpa using (tendsto_fst (f := 𝓝 (0 : TorusAmbientSpace g)) (g := 𝓝 (0 : TorusAmbientSpace g))).add tendsto_snd
  have c := d0.continuousAt.tendsto
  have t : Tendsto (fun q : TorusAmbientSpace g × TorusAmbientSpace g => R (q.1 + q.2) - (R q.1 - R 0 + R q.2)) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    simpa using (c.comp t0).sub (((c.comp tendsto_fst).sub_const (R 0)).add (c.comp tendsto_snd))
  have ad : ∀ᶠ q : TorusAmbientSpace g × TorusAmbientSpace g in 𝓝 0 ×ˢ 𝓝 0, R (q.1 + q.2) = R q.1 - R 0 + R q.2 := by
    filter_upwards [t.eventually hV, t0.eventually h, tendsto_fst.eventually h, tendsto_snd.eventually h] with q z u v w
    refine sub_eq_zero.1 (z (QuotientAddGroup.eq_iff_sub_mem.1 ?_))
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, ← u.2, ← v.2, ← w.2, ← a0, sub_zero, map_add]
  have fd : ∀ᶠ x in 𝓝 (0 : TorusAmbientSpace g), HasFDerivAt R (fderiv ℂ R 0) x := ad.curry.mono fun x hx => by
    have := (d0.hasFDerivAt.const_add (R x - R 0)).congr_of_eventuallyEq (f₁ := fun y => R (x + y)) hx
    rwa [hasFDerivAt_comp_add_left, add_zero] at this
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 fd
  let f := fderiv ℂ R 0
  have e : (Metric.ball (0 : TorusAmbientSpace g) r).EqOn R fun x => R 0 + f x :=
    Metric.isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℂ) (convex_ball _ _).isPreconnected (fun x m => (hr x m).differentiableAt.differentiableWithinAt)
      (by fun_prop) (fun x m => (hr x m).fderiv.trans (f.hasFDerivAt.const_add (R 0)).fderiv.symm) (Metric.mem_ball_self r0) (by simp)
  let H := a.eqLocus ((QuotientAddGroup.mk' Λ).comp f.toLinearMap.toAddMonoidHom)
  have o : IsOpen (H : Set (TorusAmbientSpace g)) := H.isOpen_of_mem_nhds (g := 0) (by
    filter_upwards [h, Metric.ball_mem_nhds 0 r0] with x u m
    show a x = (f x : TorusAmbientSpace g)
    rw [u.2, e m, QuotientAddGroup.mk_add, ← a0, zero_add])
  have := IsClopen.eq_univ ⟨H.isClosed_of_isOpen o, o⟩ ⟨0, H.zero_mem⟩
  exact ⟨f.toLinearMap, fun x => this.ge (Set.mem_univ x)⟩
end ProPGrothendieck.GrothendieckReductions
