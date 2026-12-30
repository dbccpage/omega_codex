import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

namespace Open1

lemma ker_ι {V Z : Scheme.{u}} (v : V ⟶ Z) : v.imageι.ker = v.ker :=
  Scheme.IdealSheafData.ker_subschemeι _

lemma abs {V Z C Γ W P : Scheme.{u}} (i : Γ ⟶ W) [IsClosedImmersion i] (m : C ⟶ Γ)
    [hm : IsOpenImmersion m] (v : V ⟶ Z) (ζ : Z ⟶ W) (φ : C ⟶ Z) (π : W ⟶ P)
    (hφ : φ ≫ ζ = m ≫ i) (k1 : v.ker ≤ φ.ker) (k2 : i.ker ≤ (v ≫ ζ).ker)
    (ho : IsOpenImmersion (v.imageι ≫ ζ ≫ π)) : IsOpenImmersion (m ≫ i ≫ π) := by
  rw [← ker_ι] at k1
  rw [Scheme.Hom.ker_comp, ← ker_ι v, ← Scheme.Hom.ker_comp] at k2
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ ≫ v.imageι = φ := ⟨_, IsClosedImmersion.lift_fac _ _ k1⟩
  obtain ⟨s, hs⟩ : ∃ s, s ≫ i = v.imageι ≫ ζ := ⟨_, IsClosedImmersion.lift_fac _ _ k2⟩
  have : Mono (s ≫ i ≫ π) := by rw [reassoc_of% hs]; infer_instance
  have : Mono s := mono_of_mono s (i ≫ π)
  have e : 𝟙 C ≫ m = ψ ≫ s := by
    rw [← cancel_mono i, Category.id_comp, Category.assoc, hs, reassoc_of% hψ, hφ]
  have : IsOpenImmersion ψ := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_horiz_isIso_mono ⟨e⟩) hm
  rw [← reassoc_of% hφ, ← hψ, Category.assoc]
  infer_instance

lemma ker_eq {A C W Z : Scheme.{u}} (g : A ⟶ W) [QuasiCompact g] (m : C ⟶ g.image)
    [IsOpenImmersion m] (φ : C ⟶ Z) : (pullback.snd g.toImage m ≫ φ).ker = φ.ker := by
  have : IsSchemeTheoreticallyDominant g.toImage := by
    refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : W.affineOpens => ⟨g.imageι ⁻¹ᵁ U.1, U.2.preimage g.imageι⟩) ?_ fun U => ?_⟩
    · exact (g.imageι.preimage_iSup _).symm.trans (by rw [iSup_affineOpens_eq_top]; rfl)
    · rw [Scheme.Hom.ker_apply]
      exact (RingHom.injective_iff_ker_eq_bot _).1 (g.toImage_app_injective U)
  have : IsSchemeTheoreticallyDominant (pullback.snd g.toImage m) := inferInstance
  rw [Scheme.Hom.ker_comp, (pullback.snd g.toImage m).ker_eq_bot, Scheme.IdealSheafData.map_bot]

lemma fac {T A B : Scheme.{u}} (i : A ⟶ B) [IsOpenImmersion i] (a : T ⟶ B)
    (h : ∀ t, a t ∈ Set.range i) : ∃ r, r ≫ i = a :=
  ⟨_, IsOpenImmersion.lift_fac i a (Set.range_subset_iff.2 h)⟩

variable {S X : Scheme.{u}} {f : X ⟶ S} {U₁ U₂ : X.Opens} (c₁ : Cpt f U₁) (c₂ : Cpt f U₂)

lemma t₁ : (gr c₁ c₂).toImage ≫ p₁ c₁ c₂ = X.homOfLE inf_le_left ≫ c₁.j := by
  rw [p₁, Scheme.Hom.toImage_imageι_assoc, gr, pullback.lift_fst]

lemma t₂ : (gr c₁ c₂).toImage ≫ p₂ c₁ c₂ = X.homOfLE inf_le_right ≫ c₂.j := by
  rw [p₂, Scheme.Hom.toImage_imageι_assoc, gr, pullback.lift_snd]

lemma pp : p₁ c₁ c₂ ≫ c₁.g = p₂ c₁ c₂ ≫ c₂.g := by
  rw [p₁, p₂, Category.assoc, Category.assoc, pullback.condition]

end Open1

open Open1 in
theorem rowOpen1 (hO : HeadOpen.{u}) (hM : RowModify.{u}) (hG : RowGraph.{u})
    (hP : RowPersist.{u}) : RowOpen1.{u} := by
  intro S X _ _ f _ _ U₁ U₂ k₁ k₂ c₁ c₂ O₁ O₂ hA
  obtain ⟨oi, -, hz⟩ := hG S X f U₁ U₂ k₁ k₂ c₁ c₂
  have : CompactSpace c₁.P := QuasiCompact.compactSpace_of_compactSpace c₁.g
  have : QuasiSeparatedSpace c₁.P := quasiSeparatedSpace_of_quasiSeparated c₁.g
  have : IsProper (p₁ c₁ c₂) := by unfold p₁; infer_instance
  have : IsProper (p₂ c₁ c₂) := by unfold p₂; infer_instance
  have : QuasiSeparatedSpace (gr c₁ c₂).image := quasiSeparatedSpace_of_quasiSeparated (p₁ c₁ c₂)
  have kC : IsCompact (core c₁ c₂ O₁ O₂ : Set (gr c₁ c₂).image) :=
    ((p₁ c₁ c₂).isCompact_preimage hA.k₁).inter_of_isOpen ((p₂ c₁ c₂).isCompact_preimage hA.k₂)
      (p₁ c₁ c₂ ⁻¹ᵁ O₁).2 (p₂ c₁ c₂ ⁻¹ᵁ O₂).2
  have : CompactSpace (core c₁ c₂ O₁ O₂).toScheme := isCompact_iff_compactSpace.1 kC
  have : CompactSpace U₁.toScheme := isCompact_iff_compactSpace.1 k₁
  obtain ⟨h, hh⟩ : ∃ h, h = (core c₁ c₂ O₁ O₂).ι ≫ p₁ c₁ c₂ := ⟨_, rfl⟩
  have : QuasiCompact h := quasiCompact_of_compactSpace h
  have : LocallyOfFiniteType h := by rw [hh]; infer_instance
  have : IsSeparated h := by rw [hh]; infer_instance
  have land : ∀ {T : Scheme.{u}} (a : T ⟶ (core c₁ c₂ O₁ O₂).toScheme),
      (∀ t, h (a t) ∈ Set.range c₁.j) →
      ∃ r, r ≫ (gr c₁ c₂).toImage = a ≫ (core c₁ c₂ O₁ O₂).ι := fun a ha => fac _ _ fun t => by
    obtain ⟨y, hy⟩ := ha t
    rw [hh, Scheme.Hom.comp_apply] at hy
    rw [Scheme.Hom.comp_apply]
    refine hz _ (Or.inl ?_)
    have h1 : y ∈ c₁.j ⁻¹ᵁ O₁ := by
      change c₁.j y ∈ O₁
      rw [hy]
      exact (a t).2.1
    rw [hA.e₁] at h1
    have h2 : y ∈ (X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).opensRange := by
      rw [Scheme.opensRange_homOfLE]
      exact ⟨y.2, h1⟩
    obtain ⟨x, rfl⟩ := h2
    exact ⟨x, by rw [Scheme.Hom.comp_apply, hy]⟩
  have ho : IsOpenImmersion (h ∣_ c₁.j.opensRange) := by
    obtain ⟨r, hr⟩ := land (h ⁻¹ᵁ c₁.j.opensRange).ι fun t => t.2
    have : IsOpenImmersion (r ≫ (gr c₁ c₂).toImage) := by rw [hr]; infer_instance
    have : IsOpenImmersion r := IsOpenImmersion.of_comp r (gr c₁ c₂).toImage
    have : IsOpenImmersion (h ∣_ c₁.j.opensRange ≫ c₁.j.opensRange.ι) := by
      have e : (h ⁻¹ᵁ c₁.j.opensRange).ι ≫ h = r ≫ X.homOfLE inf_le_left ≫ c₁.j := by
        rw [← t₁ c₁ c₂, reassoc_of% hr, ← hh]
      rw [morphismRestrict_ι, e]
      infer_instance
    exact IsOpenImmersion.of_comp _ c₁.j.opensRange.ι
  obtain ⟨P', b, ⟨K, hK, sK, hb⟩, hst⟩ := hO c₁.P _ c₁.j.opensRange h
    (isCompact_range c₁.j.continuous) ho
  obtain ⟨d, b', hb', w1, w2, w3⟩ := hM S X f U₁ c₁ K hK sK
  obtain ⟨e, he, -⟩ := hb.univ _ b' hb'.cartier
  obtain ⟨e', he', -⟩ := hb'.univ _ b hb.cartier
  have ee : e ≫ e' = 𝟙 _ := (hb'.univ _ b' hb'.cartier).unique
    (by rw [Category.assoc, he', he]) (Category.id_comp _)
  have : IsIso e' := ⟨e, (hb.univ _ b hb.cartier).unique
    (by rw [Category.assoc, he, he']) (Category.id_comp _), ee⟩
  obtain ⟨⟨γ, g1, g2, -⟩, hA'⟩ := hP S X f U₁ U₂ k₁ k₂ c₁ c₂ d c₂ b' (𝟙 _) w1
    (Category.comp_id _) w2 (Category.id_comp _)
  obtain ⟨-, qc, -⟩ := hG S X f U₁ U₂ k₁ k₂ d c₂
  refine ⟨d, c₂, _, _, hA' O₁ O₂ hA, ?_⟩
  unfold Op₁
  obtain ⟨φ, hφ⟩ := fac (core c₁ c₂ O₁ O₂).ι
    ((core d c₂ (b' ⁻¹ᵁ O₁) (𝟙 c₂.P ⁻¹ᵁ O₂)).ι ≫ γ) fun t => by
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      constructor
      · change p₁ c₁ c₂ (γ _) ∈ O₁
        rw [← Scheme.Hom.comp_apply, g1, Scheme.Hom.comp_apply]
        exact t.2.1
      · change p₂ c₁ c₂ (γ _) ∈ O₂
        rw [← Scheme.Hom.comp_apply, g2, Scheme.Hom.comp_apply]
        exact t.2.2
  have hm : IsOpenImmersion (core d c₂ (b' ⁻¹ᵁ O₁) (𝟙 c₂.P ⁻¹ᵁ O₂)).ι := inferInstance
  generalize (core d c₂ (b' ⁻¹ᵁ O₁) (𝟙 c₂.P ⁻¹ᵁ O₂)).ι = m at hφ hm ⊢
  obtain ⟨ζ, z1, z2⟩ := (IsPullback.of_hasPullback d.g c₂.g).exists_lift (pullback.snd h b ≫ e')
    (pullback.fst h b ≫ (core c₁ c₂ O₁ O₂).ι ≫ p₂ c₁ c₂) (by
      simp only [Category.assoc]
      rw [← w2, reassoc_of% he', ← pp, ← reassoc_of% hh, pullback.condition_assoc])
  obtain ⟨χ, x1, x2⟩ := (IsPullback.of_hasPullback h b).exists_lift φ (m ≫ p₁ d c₂ ≫ e) (by
    simp only [Category.assoc]
    rw [he, hh, reassoc_of% hφ, g1])
  refine abs (gr d c₂).imageι m (overPart h b c₁.j.opensRange).ι ζ χ (pullback.fst _ _) ?_ ?_ ?_ ?_
  · apply pullback.hom_ext
    · rw [Category.assoc, z1, reassoc_of% x2, ee, Category.comp_id, p₁, Category.assoc]
    · rw [Category.assoc, z2, reassoc_of% x1, reassoc_of% hφ, g2, Category.comp_id, p₂,
        Category.assoc]
  · obtain ⟨r, hr⟩ := fac (overPart h b c₁.j.opensRange).ι
      (pullback.snd (gr d c₂).toImage m ≫ χ) fun t => by
        rw [Scheme.Opens.range_ι]
        change (pullback.snd h b ≫ b) _ ∈ Set.range c₁.j
        rw [← Scheme.Hom.comp_apply, Category.assoc, reassoc_of% x2, he, ← pullback.condition_assoc,
          reassoc_of% t₁ d c₂, w1, ← Category.assoc, Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
    rw [← ker_eq (gr d c₂) m χ, ← hr]
    exact Scheme.Hom.le_ker_comp _ _
  · obtain ⟨r, hr⟩ := land ((overPart h b c₁.j.opensRange).ι ≫ pullback.fst h b) fun t => by
      rw [← Scheme.Hom.comp_apply, Category.assoc, pullback.condition, Scheme.Hom.comp_apply]
      exact t.2
    obtain ⟨r', hr'⟩ := fac d.j ((overPart h b c₁.j.opensRange).ι ≫ pullback.snd h b ≫ e')
      fun t => by
        change _ ∈ d.j.opensRange
        rw [← w3]
        change b' _ ∈ c₁.j.opensRange
        rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, he', Scheme.Hom.comp_apply]
        exact t.2
    have e1 : r ≫ X.homOfLE inf_le_left = r' := by
      rw [← cancel_mono c₁.j, Category.assoc, ← t₁ c₁ c₂, reassoc_of% hr, ← hh, pullback.condition]
      refine Eq.trans ?_ (congrArg (r' ≫ ·) w1)
      change _ = r' ≫ d.j ≫ b'
      rw [reassoc_of% hr', he']
    have e2 : (overPart h b c₁.j.opensRange).ι ≫ ζ = r ≫ gr d c₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, z1, gr.eq_1 d, pullback.lift_fst, reassoc_of% e1, hr']
      · rw [Category.assoc, Category.assoc, z2, gr.eq_1 d, pullback.lift_snd, ← t₂ c₁ c₂,
          reassoc_of% hr]
    rw [e2, ker_ι]
    exact Scheme.Hom.le_ker_comp _ _
  · rw [z1, ← Category.assoc]
    exact @IsOpenImmersion.comp _ _ _ (strictTransform h b c₁.j.opensRange) e' hst _

end FlatteningTheory
