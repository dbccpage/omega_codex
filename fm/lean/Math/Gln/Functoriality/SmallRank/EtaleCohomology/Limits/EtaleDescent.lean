import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace EtaleCohomologyTheory

theorem etale_aff_desc4d {U W₀ : SmallScheme₂} [IsAffine U] [IsAffine W₀] (g₀ : W₀ ⟶ U) [Etale g₀] :
    ∃ (A₀ B₀ : CommRingCat.{0}) (α : A₀ ⟶ Γ(U, ⊤)) (β : A₀ ⟶ B₀) (sB : W₀ ⟶ Spec B₀),
      Etale (Spec.map β) ∧ LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap ℤ A₀))) ∧
      IsPullback sB g₀ (Spec.map β) (U.isoSpec.hom ≫ Spec.map α) := by
  let φ := g₀.appTop
  let _ := φ.hom.toAlgebra
  have hEt : Algebra.Etale Γ(U, ⊤) Γ(W₀, ⊤) := by
    have := (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := g₀)).1 inferInstance
    rw [← RingHom.etale_algebraMap]; exact this
  obtain ⟨A₀, B₀, _, _, hfg, hB, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ Γ(U, ⊤) Γ(W₀, ⊤)
  let inr' : CommRingCat.of B₀ ⟶ Γ(W₀, ⊤) :=
    CommRingCat.ofHom (e.symm.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := A₀) (A := Γ(U, ⊤)) (B := B₀)).toRingHom)
  have hpo : IsPushout (CommRingCat.ofHom (algebraMap A₀ Γ(U, ⊤))) (CommRingCat.ofHom (algebraMap A₀ B₀)) φ inr' := by
    refine (CommRingCat.isPushout_tensorProduct A₀ Γ(U, ⊤) B₀).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      e.symm.toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ (by ext; rfl)
    ext r
    change e.symm (r ⊗ₜ 1) = φ.hom r
    have h1 : (r ⊗ₜ (1 : B₀) : Γ(U, ⊤) ⊗[A₀] B₀) = algebraMap Γ(U, ⊤) _ r := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [h1, e.symm.commutes]; rfl
  have hpb := (isPullback_SpecMap_of_isPushout _ _ _ _ hpo).flip
  refine ⟨CommRingCat.of A₀, CommRingCat.of B₀, CommRingCat.ofHom (algebraMap A₀ Γ(U, ⊤)),
    CommRingCat.ofHom (algebraMap A₀ B₀), W₀.isoSpec.hom ≫ Spec.map inr', ?_, ?_, ?_⟩
  · exact HasRingHomProperty.Spec_iff.2 ((RingHom.etale_algebraMap).2 hB)
  · have : Algebra.FinitePresentation ℤ A₀ :=
      (Algebra.FinitePresentation.of_finiteType).1 ((Subalgebra.fg_iff_finiteType A₀).mp hfg)
    exact HasRingHomProperty.Spec_iff.2 (RingHom.finitePresentation_algebraMap.2 this)
  · refine hpb.of_iso W₀.isoSpec.symm (Iso.refl _) U.isoSpec.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · simp
    · simp

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
set_option linter.unusedSectionVars false
namespace EtaleCohomologyTheory
variable {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ SmallScheme₂) (c : Cone F)
variable (hc : IsLimit c) [∀ i, IsQuasiCompactSeparated (F.obj i)] [∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)]
include hc

set_option backward.isDefEq.respectTransparency false in
theorem desc_nbhd {W : SmallScheme₂} (w : W ⟶ c.pt) [Etale w] (x : W) : ∃ (i : I) (W' : SmallScheme₂) (w' : W' ⟶ F.obj i)
    (_ : Etale w') (_ : IsAffine W') (b : pullback (c.π.app i) w' ⟶ W), IsOpenImmersion b ∧
      b ≫ w = pullback.fst _ _ ∧ x ∈ Set.range b := by
  obtain ⟨_, ⟨U, hU : IsAffineOpen U, rfl⟩, hxU, -⟩ :=
    c.pt.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (w x)) isOpen_univ
  obtain ⟨i, V, hV, hVU⟩ := exists_isAffineOpen_preimage_eq F c hc U hU
  subst hVU
  obtain ⟨_, ⟨W₀, hW₀ : IsAffineOpen W₀, rfl⟩, hxW₀, hW₀le⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (w ⁻¹ᵁ (c.π.app i ⁻¹ᵁ V) : Set W) from hxU)
      (w ⁻¹ᵁ (c.π.app i ⁻¹ᵁ V)).isOpen
  let W₁ : W.Opens := W₀
  have hle : W₁ ≤ w ⁻¹ᵁ (c.π.app i ⁻¹ᵁ V) := hW₀le
  have : IsAffine (c.π.app i ⁻¹ᵁ V).toScheme := hU
  have : IsAffine W₁.toScheme := hW₀
  let g₀ := w.resLE _ W₁ hle
  obtain ⟨A₀, B₀, α, β, sB, hβ, hfp, hpb⟩ := etale_aff_desc4d g₀
  have hDa : ∀ k : Over i, IsAffine ((opensDiagram F i V).obj k) := fun k => hV.preimage _
  let t : opensDiagram F i V ⟶ (Functor.const _).obj (Spec (.of ℤ)) :=
    { app _ := specZIsTerminal.from _, naturality := by intros; apply specZIsTerminal.hom_ext }
  obtain ⟨k, gk, hk1, -⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (opensDiagram F i V) t
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ A₀))) (opensCone F c i V) (isLimitOpensCone F c hc i V)
    ((c.π.app i ⁻¹ᵁ V).toScheme.isoSpec.hom ≫ Spec.map α) (by ext; apply specZIsTerminal.hom_ext)
  let Vk : (F.obj k.left).Opens := F.map k.hom ⁻¹ᵁ V
  have : IsAffine Vk.toScheme := hDa k
  let πk : (c.π.app i ⁻¹ᵁ V).toScheme ⟶ Vk.toScheme := (opensCone F c i V).π.app k
  let gk' : Vk.toScheme ⟶ Spec A₀ := gk
  have hk1' : πk ≫ gk' = (c.π.app i ⁻¹ᵁ V).toScheme.isoSpec.hom ≫ Spec.map α := hk1
  rw [← hk1'] at hpb
  let W' := pullback gk' (Spec.map β)
  let w' : W' ⟶ F.obj k.left := pullback.fst gk' (Spec.map β) ≫ Vk.ι
  have hw' : Etale w' := by
    have : Etale (pullback.fst gk' (Spec.map β)) := MorphismProperty.pullback_fst _ _ hβ
    infer_instance
  have hW' : IsAffine W' := inferInstance
  let m : W₁.toScheme ⟶ W' := pullback.lift (g₀ ≫ πk) sB (by rw [Category.assoc, hpb.w])
  have sq1 : IsPullback m g₀ (pullback.fst gk' (Spec.map β)) πk :=
    IsPullback.of_right (h₁₂ := pullback.snd gk' (Spec.map β)) (h₂₂ := gk') (v₁₃ := Spec.map β)
      (by rw [pullback.lift_snd]; exact hpb) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  have sqA : IsPullback πk (c.π.app i ⁻¹ᵁ V).ι Vk.ι (c.π.app k.left) :=
    IsOpenImmersion.isPullback _ _ _ _ (by simp only [πk, Vk, opensCone_π_app]; rw [Scheme.Hom.resLE_comp_ι])
      (by simp [Vk, ← Scheme.Hom.comp_preimage])
  have hP := (sq1.paste_vert sqA).flip
  rw [Scheme.Hom.resLE_comp_ι] at hP
  let b := hP.isoPullback.inv ≫ W₁.ι
  refine ⟨k.left, W', w', hw', hW', b, inferInstance, ?_, ?_⟩
  · simp only [b, Category.assoc]
    exact hP.isoPullback_inv_fst
  · refine ⟨hP.isoPullback.hom ⟨x, hxW₀⟩, ?_⟩
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    rfl

end EtaleCohomologyTheory
end
end
