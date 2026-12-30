import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part26

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem algebraPointsImplication2_holds : lR2 := by
  intro H X Y X' _ _ _ τ t O O' p hc hp
  have := hc.l.sm
  obtain ⟨ev, hev⟩ := exists_homeomorph_points_of_isVar hc.l
  obtain ⟨θ, hθ, hθ'⟩ := exists_ringHom_of_carriesFunctionsAlong hc.tw
  let p0 : C(Y, NonPolarizableAndCovers.Pts O) := ⟨ev ∘ p, ev.continuous.comp p.continuous⟩
  have hp0 : ∀ y (f : O), (p0 y).hom f = f.1 (p y) := fun y f => hev _ f
  obtain ⟨h1, h2, h3⟩ := H.1 O Y p0 (hp.1.homeomorph_comp ev) fun x =>
    Set.finite_coe_iff.2 ((hp.2 (ev.symm x)).subset fun y hy => by
      have hy : ev (p y) = x := hy
      simp [← hy])
  let g : O' →+* NonPolarizableAndCovers.IntFun p0 := (NonPolarizableAndCovers.toIntFun p0).comp θ
  have hg : ∀ (f : O') y, τ ((g f).1 y) = f.1 (t (p y)) := fun f y => by
    rw [hθ', ← hp0]; rfl
  have hgc : ∀ c : ℂ, g (algebraMap ℂ O' c) = algebraMap ℂ (NonPolarizableAndCovers.IntFun p0) (τ.symm c) := fun c => by
    ext y
    apply τ.injective
    rw [hg]
    simp
  obtain ⟨Z, _, p', e, hp', hov, hcont, hint⟩ := exists_algebra_points_of_cover H hc.r (NonPolarizableAndCovers.IntFun p0) g
    (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective hθ) h1)
    (h2.comp (RingHom.Finite.of_surjective _ hθ.2))
  let k : NonPolarizableAndCovers.Pts (NonPolarizableAndCovers.IntFun p0) ≃
      {φ : NonPolarizableAndCovers.IntFun p0 →+* ℂ // ∀ c, φ (g (algebraMap ℂ O' c)) = c} :=
    { toFun := fun φ => ⟨τ.toRingHom.comp φ.hom.toRingHom, fun c => by
        rw [hgc]
        change τ (φ.hom _) = c
        rw [φ.hom.commutes]
        exact τ.apply_symm_apply c⟩
      invFun := fun φ => (⟨τ.symm.toRingHom.comp φ.1, fun c => by
        have := φ.2 (τ c)
        rw [hgc, τ.symm_apply_apply] at this
        change τ.symm (φ.1 _) = c
        rw [this, τ.symm_apply_apply]⟩ : NonPolarizableAndCovers.IntFun p0 →ₐ[ℂ] ℂ)
      left_inv := fun φ => AlgHom.ext fun b => τ.symm_apply_apply _
      right_inv := fun φ => Subtype.ext (RingHom.ext fun b => τ.apply_symm_apply _) }
  let ψ : Y ≃ Z := ((Equiv.ofBijective _ h3.bijective).trans k).trans e.symm
  have hψ : ∀ y b, (e (ψ y)).1 b = τ (b.1 y) := fun y b => by
    simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  refine ⟨Z, inferInstance, p', ψ, hp, hp', fun y => ?_, fun f hf => ?_, fun f' hf' => ?_⟩
  · apply hc.r.emb.injective
    funext f
    exact (hov _ ⟨f.1, f.2⟩).trans ((hψ _ _).trans (hg _ _))
  · let b : NonPolarizableAndCovers.IntFun p0 := ⟨f, (mem_integralFunctions_iff_mem_intFun p p0 hp0 f).1 hf⟩
    exact ⟨⟨_, hcont b⟩, (hint _).2 ⟨b, fun _ => rfl⟩, fun y => hψ y b⟩
  · obtain ⟨b, hb⟩ := (hint f').1 hf'
    exact ⟨b.1, (mem_integralFunctions_iff_mem_intFun p p0 hp0 _).2 b.2, fun y => (hb _).trans (hψ _ _)⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
