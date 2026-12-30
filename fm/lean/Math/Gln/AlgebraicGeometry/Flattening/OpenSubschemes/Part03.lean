import Gln.AlgebraicGeometry.Flattening.OpenSubschemes.Part02

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory
open Open2

theorem rowOpen2 (hM : RowComap.{u}) (hC : CartierLocalCriterion.{u}) (hE : RowExt.{u}) (hO : HeadOpen.{u})
    (hMo : RowModify.{u}) (hE2 : RowExt2.{u}) (hS : RowStrict.{u}) (hG : RowGraph.{u})
    (hP : RowPersist.{u}) : RowOpen2.{u} := by
  intro S X _ _ f _ _ U₁ U₂ h₁ h₂ c₁ c₂ O₁ O₂ hA hop
  have : CompactSpace U₁.toScheme := isCompact_iff_compactSpace.1 h₁
  have : CompactSpace U₂.toScheme := isCompact_iff_compactSpace.1 h₂
  have := cpt hA
  obtain ⟨t, ht, t₁, t₂⟩ := sec hA
  obtain ⟨_, -, G⟩ := hG S X f U₁ U₂ h₁ h₂ c₁ c₂
  have hW : ∀ z : (core c₁ c₂ O₁ O₂).toScheme, ((core c₁ c₂ O₁ O₂).ι ≫ p₁ c₁ c₂) z ∈ O₁ ∧
    ((core c₁ c₂ O₁ O₂).ι ≫ p₂ c₁ c₂) z ∈ O₂ := fun z => z.2
  have hW' : ∀ z, p₁ c₁ c₂ z ∈ O₁ → p₂ c₁ c₂ z ∈ O₂ → z ∈ Set.range (core c₁ c₂ O₁ O₂).ι :=
    fun z a b => ⟨⟨z, a, b⟩, rfl⟩
  unfold Op₁ at hop
  generalize core c₁ c₂ O₁ O₂ = W at *
  have : IsOpenImmersion (t ≫ W.ι) := by rw [ht]; infer_instance
  have := IsOpenImmersion.of_comp t W.ι
  have : IsOpenImmersion (t ≫ W.ι ≫ p₂ c₁ c₂) := by rw [t₂]; infer_instance
  have back : ∀ z, W.ι z ∈ Set.range (gr c₁ c₂).toImage → z ∈ Set.range t := fun z ⟨y, hy⟩ =>
    ⟨y, W.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, ht, hy])⟩
  have r₁ : ∀ z, (W.ι ≫ p₁ c₁ c₂) z ∈ c₁.j.opensRange ↔ z ∈ Set.range t := fun z =>
    ⟨fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := (m₁ hA x).1 (hx ▸ (hW z).1)
      exact back z (G _ (.inl ⟨y, hx⟩)), by
      rintro ⟨y, rfl⟩
      rw [← Scheme.Hom.comp_apply, t₁]; exact ⟨_, rfl⟩⟩
  have r₂ : ∀ z, (W.ι ≫ p₂ c₁ c₂) z ∈ c₂.j.opensRange ↔ z ∈ Set.range t := fun z =>
    ⟨fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := (m₂ hA x).1 (hx ▸ (hW z).2)
      exact back z (G _ (.inr (.inl ⟨y, hx⟩))), by
      rintro ⟨y, rfl⟩
      rw [← Scheme.Hom.comp_apply, t₂]; exact ⟨_, rfl⟩⟩
  have := quasiSeparatedSpace_of_quasiSeparated (W.ι ≫ p₂ c₁ c₂)
  obtain ⟨S', b, ⟨I, hI, hs, hb⟩, ho⟩ := hO c₂.P W c₂.j.opensRange (W.ι ≫ p₂ c₁ c₂)
    (isCompact_range c₂.j.continuous) (res _ t _ fun z => (r₂ z).1)
  obtain ⟨d₂, b₂, hb₂, j₂, g₂, -⟩ := hMo S X f U₂ c₂ I hI hs
  obtain ⟨K, hK, hKs, hKJ⟩ := hE2 c₁.P W (W.ι ≫ p₁ c₁ c₂) c₁.j.opensRange (I.comap (W.ι ≫ p₂ c₁ c₂))
    (isCompact_range c₁.j.continuous) (fin hM hE _ hI) (by
      rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, hs]
      exact Set.ext fun z => ((r₂ z).trans (r₁ z).symm).not)
  obtain ⟨d₁, b₁, hb₁, j₁, g₁, -⟩ := hMo S X f U₁ c₁ K hK hKs
  have B₁ := (hS _ _ _ K b₁ (W.ι ≫ p₁ c₁ c₂) hb₁).1 hop
  rw [hKJ] at B₁
  obtain ⟨e₁, _, he₁⟩ := uniq B₁ ((hS _ _ _ I b (W.ι ≫ p₂ c₁ c₂) hb).2 _ hs)
  obtain ⟨e₂, _, he₂⟩ := uniq hb hb₂
  obtain ⟨a₂, _, ha₂⟩ : ∃ a₂ : pullback (W.ι ≫ p₁ c₁ c₂) b₁ ⟶ d₂.P, IsOpenImmersion a₂ ∧
      a₂ ≫ b₂ = pullback.fst _ _ ≫ W.ι ≫ p₂ c₁ c₂ :=
    ⟨e₁ ≫ strictTransform _ b _ ≫ e₂, inferInstance, by
      rw [← he₁, strictTransform]
      simp only [Category.assoc, he₂, pullback.condition]⟩
  obtain ⟨⟨γ, γ₁, γ₂, -⟩, hA'⟩ := hP S X f U₁ U₂ h₁ h₂ c₁ c₂ d₁ d₂ b₁ b₂ j₁ j₂ g₁ g₂
  replace hA' := hA' O₁ O₂ hA
  refine ⟨d₁, d₂, _, _, hA', ?_⟩
  have := cpt hA'
  obtain ⟨s, hs', s₁, s₂⟩ := sec hA'
  obtain ⟨-, _, -⟩ := hG S X f U₁ U₂ h₁ h₂ d₁ d₂
  have hr : Set.range ((core d₁ d₂ (b₁ ⁻¹ᵁ O₁) (b₂ ⁻¹ᵁ O₂)).ι ≫ γ) ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    refine hW' _ ?_ ?_ <;> rw [← Scheme.Hom.comp_apply, Category.assoc]
    · rw [γ₁]; exact z.2.1
    · rw [γ₂]; exact z.2.2
  unfold Op₁ Op₂
  generalize core d₁ d₂ (b₁ ⁻¹ᵁ O₁) (b₂ ⁻¹ᵁ O₂) = C at *
  obtain ⟨r, q₀, q₁⟩ : ∃ r : C.toScheme ⟶ pullback (W.ι ≫ p₁ c₁ c₂) b₁,
      r ≫ pullback.fst _ _ ≫ W.ι = C.ι ≫ γ ∧ r ≫ pullback.snd _ _ = C.ι ≫ p₁ d₁ d₂ :=
    ⟨pullback.lift (IsOpenImmersion.lift W.ι _ hr) (C.ι ≫ p₁ d₁ d₂) (by
      rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, γ₁]),
      by rw [pullback.lift_fst_assoc, IsOpenImmersion.lift_fac], pullback.lift_snd _ _ _⟩
  have E : (r ≫ a₂) ≫ b₂ = (C.ι ≫ p₂ d₁ d₂) ≫ b₂ := by
    rw [Category.assoc, Category.assoc, ha₂, reassoc_of% q₀, γ₂]
  have := dom_toImage (gr d₁ d₂)
  have q₂ : r ≫ a₂ = C.ι ≫ p₂ d₁ d₂ := by
    refine ext s (dom (gr d₁ d₂).toImage C.ι (𝟙 _) s (by rw [hs', Category.id_comp]) fun x _ => ⟨x, rfl⟩) d₂.g
      (by simpa only [Category.assoc, g₂] using congrArg (· ≫ c₂.g) E) ?_
    refine (hb₂.univ _ ((X.homOfLE inf_le_right ≫ d₂.j) ≫ b₂) ?_).unique (by rw [Category.assoc, E, ← Category.assoc, s₂]) (by rw [s₂])
    rw [Scheme.IdealSheafData.comap_comp]
    exact (hC _ _).2.1 _ _ hb₂.cartier
  have w : pullback.snd (W.ι ≫ p₁ c₁ c₂) b₁ ≫ d₁.g = a₂ ≫ d₂.g := by
    rw [← g₁, ← g₂, reassoc_of% ha₂, ← pullback.condition_assoc]
    simp only [p₁, p₂, Category.assoc, pullback.condition]
  have : IsImmersion (r ≫ pullback.lift _ _ w) := by
    have : r ≫ pullback.lift _ _ w = C.ι ≫ (gr d₁ d₂).imageι := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, q₁, p₁, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, q₂, p₂, Category.assoc]
    rw [this]; infer_instance
  have := IsImmersion.of_comp r (pullback.lift _ _ w)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd (W.ι ≫ p₁ c₁ c₂) b₁)
  have k := Scheme.Hom.le_ker_comp s r
  rw [dom d₁.j (pullback.snd (W.ι ≫ p₁ c₁ c₂) b₁) (X.homOfLE inf_le_left) (s ≫ r) (by rw [Category.assoc, q₁, s₁])
    fun x ⟨z, hz⟩ => (m₁ hA x).1 (by
      rw [← j₁, Scheme.Hom.comp_apply, ← hz, ← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      exact (hW _).1), le_bot_iff] at k
  have : IsIso r.imageι := (Scheme.isIso_subschemeι_iff_eq_bot _).2 k
  have : IsOpenImmersion r := by rw [← r.toImage_imageι]; infer_instance
  rw [← q₁, ← q₂]
  exact ⟨inferInstance, inferInstance⟩

end FlatteningTheory
