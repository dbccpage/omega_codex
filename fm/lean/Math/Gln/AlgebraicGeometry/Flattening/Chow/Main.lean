import Gln.AlgebraicGeometry.Flattening.Chow.DenseOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Chow

lemma split {X : Scheme.{u}} (W : X.Opens) [QuasiCompact W.ι] : ∃ (U : Scheme.{u}) (u : U ⟶ X),
    QuasiCompact u ∧ Surjective u ∧ IsClosed ((u ⁻¹ᵁ W : U.Opens) : Set U) := by
  obtain ⟨Z, c, _, hc⟩ : ∃ (Z : Scheme.{u}) (c : Z ⟶ X), QuasiCompact c ∧
      Set.range c = (W : Set X)ᶜ :=
    ⟨_, (Scheme.IdealSheafData.vanishingIdeal ⟨_, W.2.isClosed_compl⟩).subschemeι, inferInstance,
      by rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl⟩
  obtain ⟨U, a, b, u, _, _, ha, hb, h⟩ : ∃ (U : Scheme.{u}) (a : W.toScheme ⟶ U) (b : Z ⟶ U)
      (u : U ⟶ X), IsOpenImmersion a ∧ IsOpenImmersion b ∧ (∀ p, u (a p) = W.ι p) ∧
      (∀ p, u (b p) = c p) ∧ ∀ p, p ∈ Set.range a ∨ p ∈ Set.range b :=
    ⟨_, coprod.inl, coprod.inr, coprod.desc W.ι c, inferInstance, inferInstance,
      fun p => by rw [← Scheme.Hom.comp_apply, coprod.inl_desc],
      fun p => by rw [← Scheme.Hom.comp_apply, coprod.inr_desc],
      fun p => (isCompl_range_inl_inr W.toScheme Z).sup_eq_top.ge (Set.mem_univ p)⟩
  refine ⟨U, u, ⟨fun K hK hK' => ?_⟩, ⟨fun p => ?_⟩, ?_⟩
  · convert ((QuasiCompact.isCompact_preimage (f := W.ι) K hK hK').image a.continuous).union
      ((QuasiCompact.isCompact_preimage (f := c) K hK hK').image b.continuous) using 1
    refine Set.ext fun p => ⟨fun hp => ?_, ?_⟩
    · rcases h p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨q, (ha q ▸ hp : W.ι q ∈ K), rfl⟩
      · exact Or.inr ⟨q, (hb q ▸ hp : c q ∈ K), rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ((ha q).symm ▸ hq : u (a q) ∈ K)
      · exact ((hb q).symm ▸ hq : u (b q) ∈ K)
  · by_cases hp : p ∈ W
    · exact ⟨_, ha ⟨p, hp⟩⟩
    · obtain ⟨q, rfl⟩ := hc.ge hp
      exact ⟨_, hb q⟩
  · convert b.isOpenEmbedding.isOpen_range.isClosed_compl using 1
    refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
    · rintro hp ⟨q, rfl⟩
      exact hc.le ⟨q, rfl⟩ (hb q ▸ hp : c q ∈ W)
    · obtain ⟨q, rfl⟩ := (h p).resolve_right hp
      exact ((ha q).symm ▸ q.2 : u (a q) ∈ W)

lemma strata {X : Scheme.{u}} {ι : Type u} (W : ι → X.Opens) (hW : ∀ i, QuasiCompact (W i).ι)
    (s : Finset ι) : ∃ (U : Scheme.{u}) (u : U ⟶ X), QuasiCompact u ∧ Surjective u ∧
      ∀ i ∈ s, IsClosed ((u ⁻¹ᵁ W i : U.Opens) : Set U) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, 𝟙 X, inferInstance, inferInstance, by simp⟩
  | insert i s _ ih =>
    obtain ⟨U, u, _, _, h⟩ := ih
    have : QuasiCompact (u ⁻¹ᵁ W i).ι :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_morphismRestrict u (W i))
        (hW i)
    obtain ⟨U', u', _, _, h'⟩ := split (u ⁻¹ᵁ W i)
    refine ⟨U', u' ≫ u, inferInstance, inferInstance, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h'
    · exact (h j hj).preimage u'.continuous

theorem headFin : HeadChowFin.{u} := by
  intro S X _ _ f _ _ _ hX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨ι, _, W, -, H⟩ := main f
  obtain ⟨U, h1, h2, h3⟩ := dense_open hX W
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.1 h1
  obtain ⟨n, γ, h4, h5⟩ := H _ U.ι h3
  have : IsDominant (γ ≫ projSpace.over n X) := by
    rw [h4]
    exact ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  exact ⟨_, _, cover_of f γ h5, modif U h2 _ γ h4⟩

theorem headAll : HeadChowAll.{u} := by
  intro S X _ _ f _ _ _
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨ι, _, W, hW, H⟩ := main f
  have := Fintype.ofFinite ι
  obtain ⟨U, u, _, _, h⟩ := strata W (fun i =>
    have : CompactSpace (W i).toScheme := isCompact_iff_compactSpace.1 (hW i)
    inferInstance) Finset.univ
  obtain ⟨n, γ, h4, h5⟩ := H U u fun i => h i (Finset.mem_univ i)
  have : IsDominant (γ ≫ projSpace.over n X) := by rw [h4]; infer_instance
  exact ⟨_, _, cover_of f γ h5⟩

theorem headNoeth : HeadChowNoeth.{u} := by
  intro S X _ f _ _ _
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  exact headFin S X f NoetherianSpace.finite_irreducibleComponents

end FlatteningTheory.Chow

theorem FlatteningTheory.chow : FlatteningTheory.TopChow.{u} :=
  ⟨FlatteningTheory.Chow.headNoeth, FlatteningTheory.Chow.headFin, FlatteningTheory.Chow.headAll⟩
