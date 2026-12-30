import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix MeasureTheory Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.SameP

variable {ι : Type} {G G' Γ : Cpt} {F : ι → G → Prop} {F' : ι → G' → Prop} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop}

theorem isClosed_cen (γ : G →ₜ* Γ) : IsClosed (IdentityComponentCentre γ : Set G) := (isClosed_continuousHomKer γ).inter (Set.isClosed_centralizer _)

theorem images (h1 : St_char) (s : Strong γ γ' S) {Φ} (a : Aligned γ γ' S Φ) {d} (ρ : Rep G d) (ρ' : Rep G' d) (t : AgreeOnRelated S (tr ρ) (tr ρ')) (σ : Γ) :
    ∃ B, (fun g => B * ρ g * B⁻¹) '' (pre γ (.zpowers σ) : Set G) = ρ' '' (pre γ' (.zpowers σ) : Set G') := by
  obtain ⟨g, rfl⟩ := s.1.1 σ
  obtain ⟨⟨-, φ, hφ⟩, a⟩ := a
  obtain ⟨C, l, i, g', m⟩ := a g
  obtain ⟨B, hB⟩ := (h1 ((G.prod G').sub _ C.isClosed_topologicalClosure)).2.2.2 d (ρ.comp ((ContinuousMonoidHom.fst _ _).comp (incl _)))
    (ρ'.comp ((ContinuousMonoidHom.snd _ _).comp (incl _))) (funext fun p => t _ _ (closure_minimal i s.2.2.1.closed p.2))
  have hB x x' (h : (x, x') ∈ C) : ρ' x' = B * ρ x * B⁻¹ ∧ γ x = γ' x' := ⟨hB ⟨_, subset_closure h⟩, s.2.2.1.same _ _ (i _ h)⟩
  have c (n : ℤ) (k : componentMapKernel γ) : (g ^ n * k, g' ^ n * φ k) ∈ C := mul_mem (zpow_mem m n) (l ((hφ _).2 ⟨k, rfl⟩))
  refine ⟨B, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨n, e⟩, rfl⟩
    have e : γ g ^ n = γ x := e
    have := hB _ _ (c n ⟨(g ^ n)⁻¹ * x, by rw [mem_continuousHomKer_iff, map_mul, map_inv, map_zpow, e, inv_mul_cancel]⟩)
    rw [mul_inv_cancel_left] at this
    exact ⟨_, ⟨n, e.trans this.2⟩, this.1⟩
  · rintro _ ⟨x, ⟨n, e⟩, rfl⟩
    have e : γ g ^ n = γ' x := e
    have := hB _ _ (c n (φ.symm ⟨(g' ^ n)⁻¹ * x, by rw [mem_continuousHomKer_iff, map_mul, map_inv, map_zpow, ← e, (hB _ _ m).2, inv_mul_cancel]⟩))
    rw [φ.apply_symm_apply, mul_inv_cancel_left] at this
    exact ⟨_, ⟨n, e.trans this.2.symm⟩, this.1.symm⟩

theorem agree (al : Alike F F') {N : Subgroup G} {N' : Subgroup G'} [N.Normal] [N'.Normal] {e e' : G ⧸ N ≃ₜ* G' ⧸ N'} (a : Adapted F F' γ γ' N N' e)
    (a' : Adapted F F' γ γ' N N' e') (g : G) {f} (c : IsUnitaryRepCharacter f) : f (e g) = f (e' g) := by
  obtain ⟨d, ρ, rfl⟩ := id c
  by_contra n
  have k (e : G ⧸ N ≃ₜ* G' ⧸ N') : Continuous fun g : G => tr ρ (e g) := c.continuous.comp (e.continuous.comp QuotientGroup.continuous_mk)
  obtain ⟨v, ⟨u, o, m⟩, ⟨u', m'⟩, p, p'⟩ := ((al.1.1.2 _ (isOpen_ne_fun (k e) (k e')) ⟨g, n⟩).and_eventually (al.2.1.1.and ((a.2 _ ρ).and (a'.2 _ ρ)))).exists
  obtain ⟨y, hy⟩ := p _ _ _ ⟨u, m, rfl⟩ ⟨u', m', rfl⟩ rfl
  obtain ⟨y', hy'⟩ := p' _ _ _ ⟨u, m, rfl⟩ ⟨u', m', rfl⟩ rfl
  exact o (((congrArg (·.1.trace) hy).trans (c.conj _ _)).trans ((congrArg (·.1.trace) hy').trans (c.conj _ _)).symm)

theorem unique (h1 : St_char) (h40 : St_rigid) (gen : Generic Γ) (o : Over γ) (al : Alike F F') {e e'} (a : Adapted F F' γ γ' (IdentityComponentCentre γ) (IdentityComponentCentre γ') e)
    (a' : Adapted F F' γ γ' (IdentityComponentCentre γ) (IdentityComponentCentre γ') e') : ∃ y ∈ componentMapKernel γ, ∀ g, e' (QuotientGroup.mk g) = e (QuotientGroup.mk (y * g * y⁻¹)) := by
  have od : Over (desc (IdentityComponentCentre γ) γ inf_le_left) := ⟨fun σ => let ⟨g, e⟩ := o.1 σ; ⟨g, e⟩, by
    convert o.2.image _ (QuotientGroup.continuous_mk (N := IdentityComponentCentre γ)).continuousOn
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => e ▸ h⟩⟩
  obtain ⟨y, k, hy⟩ := ((h40 (G.quot _ (isClosed_cen γ)) Γ _ gen od).2 (e'.trans e.symm) fun g => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨h, eh⟩ := QuotientGroup.mk_surjective (e.symm (e' g))
    obtain ⟨g', eg⟩ := QuotientGroup.mk_surjective (e' g)
    refine ⟨(congrArg _ eh).symm.trans ((a.1 h g' (by rw [eh, eg, e.apply_symm_apply])).trans (a'.1 g g' eg.symm).symm), ?_⟩
    simpa using (e.symm : G' ⧸ IdentityComponentCentre γ' →* G ⧸ IdentityComponentCentre γ).map_isConj ((h1 (G'.quot _ (isClosed_cen γ'))).2.2.1 _ _ fun f c => agree al a a' g c)).2
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨y, k, fun g => e.symm_apply_eq.1 (mul_inv_eq_one.1 ?_)⟩
  have (z) (h : z ∈ IdentityComponentCentre (desc (IdentityComponentCentre γ) γ inf_le_left)) : z = 1 := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    exact (QuotientGroup.eq_one_iff z).2 ((h40 G Γ γ gen o).1 z h.1 fun x m => (QuotientGroup.eq_one_iff _).1
      (commutatorElement_eq_one_iff_mul_comm.2 (h.2 (x : G ⧸ IdentityComponentCentre γ) m).symm))
  exact this _ (hy g).2

end SameP
open SameP
theorem s_same (h1 : St_char) (h4 : St_match) (h6 : St_classes) (h13 : St_strong) (h38 : St_limit) (h39 : St_adjoint) (h40 : St_rigid) : St_same := by
  intro ι G G' Γ F F' γ γ' gen o o' al tw
  have := gen.td
  obtain ⟨m, k⟩ := h4 ι G G' F F' al
  obtain ⟨s, sub⟩ := h13 G G' Γ γ γ' _ ⟨gen, o, o', m, fun g g' r => (h1 Γ).2.2.1 _ _ fun f c => by simpa using r _ _ (c.comp γ) (c.comp γ') (tw f c) 1⟩
  obtain ⟨Φ, a⟩ := h38 G G' Γ γ γ' _ s
  obtain ⟨e, he⟩ := h39 G G' Γ γ γ' _ s
  have ad : Adapted F F' γ γ' (IdentityComponentCentre γ) (IdentityComponentCentre γ') e := by
    refine ⟨fun g g' h => ?_, fun H _ _ _ _ π => ?_⟩
    · obtain ⟨x, r, ex⟩ := he g
      exact (s.2.2.1.same _ _ r).trans (congrArg (desc (IdentityComponentCentre γ') γ' inf_le_left) (ex.symm.trans h))
    · filter_upwards [k H (π.comp (proj _))] with v p
      rintro _ _ _ ⟨u, f, rfl⟩ ⟨u', f', rfl⟩ rfl
      obtain ⟨x, r, ex⟩ := he u
      obtain ⟨y, hy⟩ := p u u' x f f' (sub _ _ r)
      exact ⟨y, ex ▸ hy⟩
  exact ⟨⟨m, h6 _ _ _ m, k⟩, ⟨_, Φ, sub, s, a⟩, fun d ρ ρ' t => images h1 s a ρ ρ' fun g g' r => by simpa using sub _ _ r _ _ (isCh_tr_rep ρ) (isCh_tr_rep ρ') t 1,
    e, ad, fun e' a' => unique h1 h40 gen o al ad a'⟩
end GeneralLinearForms.Unique
