import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part11

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem eq_of_forall_finite_quotient_eq (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (a b : H)
    (h : ∀ (Γ : Type) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
      (ρ : H →ₜ* Γ), ρ a = ρ b) : a = b := by
  by_contra hne
  have h1 : (1 : H) ∈ ({a⁻¹ * b}ᶜ : Set H) := by
    intro e
    exact hne (inv_mul_eq_one.mp (Set.mem_singleton_iff.mp e).symm)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := a⁻¹ * b)).isOpen_compl h1
  haveI : DiscreteTopology (H ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  haveI : Finite (H ⧸ N.toSubgroup) := finite_of_compact_of_discrete
  have e := h (H ⧸ N.toSubgroup) ⟨QuotientGroup.mk' N.toSubgroup, QuotientGroup.continuous_mk⟩
  have e' : (a : H ⧸ N.toSubgroup) = b := e
  exact hN (QuotientGroup.eq.mp e') rfl

theorem carriesFunctionsAlong_symm {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {τ : ℂ ≃+* ℂ}
    {t : X ≃ X'} {A : Set C(X, ℂ)} {A' : Set C(X', ℂ)} (h : CarriesFunctionsAlong τ t A A') :
    CarriesFunctionsAlong τ.symm t.symm A' A := by
  refine ⟨fun f' hf' => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf, e⟩ := h.2 f' hf'
    refine ⟨f, hf, fun x => ?_⟩
    have := e (t.symm x)
    rw [t.apply_symm_apply] at this
    rw [this, τ.symm_apply_apply]
  · obtain ⟨f', hf', e⟩ := h.1 f hf
    refine ⟨f', hf', fun x => ?_⟩
    have := e (t.symm x)
    rw [t.apply_symm_apply] at this
    rw [this, τ.symm_apply_apply]

theorem galoisUniquenessImplication_holds : galoisUniquenessImplication := by
  intro c1 c3 r2 X X' _ _ τ t O O' hc x y g hg g' g'' h' h''
  refine eq_of_forall_finite_quotient_eq (G X') g' g'' fun Γ _ _ _ _ ρ => ?_
  obtain ⟨Y', _, p', e, hp', he, hm⟩ := c3 X' Γ ρ hc.r.nice
  obtain ⟨Y, _, p, φ, hφ⟩ :=
    r2 X' Y' X τ.symm t.symm O' O p' ⟨hc.r, hc.l, carriesFunctionsAlong_symm hc.tw⟩ hp'
  have hov : ∀ w, p' (φ.symm w) = t (p w) := fun w => by
    have := hφ.projComm (φ.symm w)
    rw [φ.apply_symm_apply] at this
    rw [this, t.apply_symm_apply]
  have hC : CjC τ t O O' p p' φ.symm := ⟨hφ.r, hφ.l, hov, carriesFunctionsAlong_symm hφ.tw⟩
  have hr : p (φ (e (t x, 1))) = x := by
    rw [hφ.projComm, he, t.symm_apply_apply]
  obtain ⟨s, ⟨hs, hmv⟩, -⟩ := c1 X Y p hφ.r (φ (e (t x, 1))) y g (by rw [hr]; exact hg)
  have m' := h'.2 Y Y' p p' φ.symm hC _ s hr hs hmv
  have m'' := h''.2 Y Y' p p' φ.symm hC _ s hr hs hmv
  obtain ⟨⟨z, b⟩, hb⟩ := e.surjective (φ.symm s)
  rw [φ.symm_apply_apply, ← hb] at m' m''
  have e1 := hm _ _ _ _ _ m'
  have e2 := hm _ _ _ _ _ m''
  rw [mul_one] at e1 e2
  exact e1.symm.trans e2

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
