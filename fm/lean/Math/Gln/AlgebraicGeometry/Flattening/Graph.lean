import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

namespace Graph

lemma mem_range {U T Q : Scheme.{u}} (γ : U ⟶ Q) [QuasiCompact γ] (s : U ⟶ T) (i : T ⟶ Q)
    [IsClosedImmersion s] [IsOpenImmersion i] (e : s ≫ i = γ) (z : γ.image)
    (hz : γ.imageι z ∈ Set.range i) : z ∈ Set.range γ.toImage := by
  obtain ⟨t, ht⟩ := hz
  have h1 : γ.imageι z ∈ closure (γ.imageι '' Set.range γ.toImage) :=
    image_closure_subset_closure_image γ.imageι.continuous ⟨z, γ.toImage.denseRange z, rfl⟩
  have h0 : ∀ x, γ.imageι (γ.toImage x) = i (s x) := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e, Scheme.Hom.toImage_imageι]
  have h2 : γ.imageι '' Set.range γ.toImage = i '' Set.range s := by
    rw [← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext h0)
  rw [h2, ← ht, ← Set.mem_preimage,
    ← i.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    s.isClosedEmbedding.isClosed_range.closure_eq] at h1
  obtain ⟨x, rfl⟩ := h1
  exact ⟨x, γ.imageι.isClosedEmbedding.injective ((h0 x).trans ht)⟩

lemma mem_range' {U Q P : Scheme.{u}} (γ : U ⟶ Q) [QuasiCompact γ] (π : Q ⟶ P) [IsSeparated π]
    (a : U ⟶ P) [IsOpenImmersion a] (e : γ ≫ π = a) (z : γ.image)
    (hz : (γ.imageι ≫ π) z ∈ Set.range a) : z ∈ Set.range γ.toImage := by
  let s : U ⟶ pullback π a := pullback.lift γ (𝟙 U) (by simp [e])
  have : IsClosedImmersion (s ≫ pullback.snd π a) := by
    rw [pullback.lift_snd]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s (pullback.snd π a)
  refine mem_range γ s (pullback.fst π a) (pullback.lift_fst _ _ _) z ?_
  rw [Scheme.Pullback.range_fst]
  exact hz

end Graph

open Graph in
theorem rowGraph : RowGraph.{u} := by
  intro S X _ _ f _ _ U₁ U₂ h₁ h₂ c₁ c₂
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : CompactSpace (U₁ ⊓ U₂).toScheme :=
    isCompact_iff_compactSpace.1 (QuasiSeparatedSpace.inter_isCompact _ _ U₁.2 h₁ U₂.2 h₂)
  have : QuasiSeparatedSpace (pullback c₁.g c₂.g : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst c₁.g c₂.g ≫ c₁.g)
  have hq : QuasiCompact (gr c₁ c₂) := inferInstance
  have e₁ : gr c₁ c₂ ≫ pullback.fst _ _ = X.homOfLE inf_le_left ≫ c₁.j := pullback.lift_fst _ _ _
  have e₂ : gr c₁ c₂ ≫ pullback.snd _ _ = X.homOfLE inf_le_right ≫ c₂.j := pullback.lift_snd _ _ _
  have : IsImmersion (gr c₁ c₂ ≫ pullback.fst _ _) := by rw [e₁]; infer_instance
  have : IsImmersion (gr c₁ c₂) := IsImmersion.of_comp _ (pullback.fst _ _)
  refine ⟨inferInstance, hq, fun z hz => ?_⟩
  rcases hz with hz | hz | hz
  · exact mem_range' _ _ _ e₁ z hz
  · exact mem_range' _ _ _ e₂ z hz
  · refine mem_range (gr c₁ c₂)
      ((isPullback_opens_inf U₁ U₂).isoPullback.hom ≫ pullback.mapDesc U₁.ι U₂.ι f)
      (pullback.map (U₁.ι ≫ f) (U₂.ι ≫ f) c₁.g c₂.g c₁.j c₂.j (𝟙 S) (by simp [c₁.w])
        (by simp [c₂.w])) ?_ z ?_
    · apply pullback.hom_ext
      · rw [e₁]
        simp [pullback.map, pullback.mapDesc, pullback.lift_fst, pullback.lift_fst_assoc]
      · rw [e₂]
        simp [pullback.map, pullback.mapDesc, pullback.lift_snd, pullback.lift_snd_assoc]
    · rw [Scheme.Pullback.range_map]
      exact hz

theorem rowPersist : RowPersist.{u} := by
  intro S X _ _ f _ _ U₁ U₂ _ _ c₁ c₂ d₁ d₂ b₁ b₂ j₁ j₂ g₁ g₂
  let β : pullback d₁.g d₂.g ⟶ pullback c₁.g c₂.g :=
    pullback.map _ _ _ _ b₁ b₂ (𝟙 S) (by simp [g₁]) (by simp [g₂])
  have β₁ : β ≫ pullback.fst _ _ = pullback.fst _ _ ≫ b₁ := pullback.lift_fst _ _ _
  have β₂ : β ≫ pullback.snd _ _ = pullback.snd _ _ ≫ b₂ := pullback.lift_snd _ _ _
  have hβ : gr d₁ d₂ ≫ β = gr c₁ c₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, β₁, gr, gr, pullback.lift_fst_assoc, pullback.lift_fst,
        Category.assoc, j₁]
    · rw [Category.assoc, β₂, gr, gr, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.assoc, j₂]
  have hk : (gr c₁ c₂).ker ≤ (gr d₁ d₂).ker.map β := by
    rw [← hβ, Scheme.Hom.ker_comp]
  obtain ⟨γ, hγ⟩ : ∃ γ : (gr d₁ d₂).image ⟶ (gr c₁ c₂).image,
      γ ≫ (gr c₁ c₂).imageι = (gr d₁ d₂).imageι ≫ β :=
    ⟨_, Scheme.IdealSheafData.subschemeMap_subschemeι _ _ β hk⟩
  have q₁ : γ ≫ p₁ c₁ c₂ = p₁ d₁ d₂ ≫ b₁ := by
    rw [p₁, p₁, ← Category.assoc, hγ, Category.assoc, Category.assoc, β₁]
  have q₂ : γ ≫ p₂ c₁ c₂ = p₂ d₁ d₂ ≫ b₂ := by
    rw [p₂, p₂, ← Category.assoc, hγ, Category.assoc, Category.assoc, β₂]
  refine ⟨⟨γ, q₁, q₂, ?_⟩, fun O₁ O₂ h => ?_⟩
  · rw [← cancel_mono (gr c₁ c₂).imageι, Category.assoc, hγ, ← Category.assoc,
      Scheme.Hom.toImage_imageι, Scheme.Hom.toImage_imageι, hβ]
  · have : QuasiCompact (b₁ ≫ c₁.g) := by rw [g₁]; infer_instance
    have : QuasiCompact (b₂ ≫ c₂.g) := by rw [g₂]; infer_instance
    have : QuasiCompact b₁ := QuasiCompact.of_comp b₁ c₁.g
    have : QuasiCompact b₂ := QuasiCompact.of_comp b₂ c₂.g
    refine ⟨QuasiCompact.isCompact_preimage (f := b₁) _ O₁.2 h.k₁,
      QuasiCompact.isCompact_preimage (f := b₂) _ O₂.2 h.k₂, ?_, ?_, fun z => ?_⟩
    · rw [← h.e₁, ← j₁]; rfl
    · rw [← h.e₂, ← j₂]; rfl
    · have := h.cov (γ z)
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, q₁, q₂] at this
      exact this

end FlatteningTheory
