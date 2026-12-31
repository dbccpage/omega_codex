import Gln.AlgebraicGeometry.Flattening.Gluing.Properness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Join

theorem side {X G W U V : Scheme.{u}} [CompactSpace X] (p : G ⟶ X) [IsProper p] (ι : W ⟶ G) [IsOpenImmersion (ι ≫ p)]
    (O : X.Opens) (D : G.Opens) (hD : IsCompact (D : Set G)) (cov : ∀ z, p z ∈ O ∨ z ∈ D)
    (hι : ∀ z, z ∈ Set.range ι ↔ p z ∈ O ∧ z ∈ D) (j : V ⟶ X) [IsOpenImmersion j] [IsDominant j] (h : U ⟶ V) (t : U ⟶ W)
    [IsDominant (t ≫ ι)] (e : (t ≫ ι) ≫ p = h ≫ j) (hj : ∀ v, j v ∈ O → v ∈ Set.range h) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ X) (_ : IsOpenImmersion y) (w : W ⟶ Y) (_ : IsOpenImmersion w) (u : V ⟶ Y)
      (_ : IsOpenImmersion u) (_ : CompactSpace Y), w ≫ y = ι ≫ p ∧ u ≫ y = j ∧ (∀ z, p z ∈ Set.range y ↔ z ∈ D) ∧
      (∀ x ∉ O, x ∈ Set.range y) ∧ ∀ x, y x ∈ O → x ∈ Set.range w := by
  have : IsDominant ι := .of_comp t ι
  let Y : X.Opens := ⟨(p '' (D : Set G)ᶜ)ᶜ, (p.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩
  have hY : ∀ x, x ∈ Set.range Y.ι ↔ ∀ z, p z = x → z ∈ D := fun x => by
    rw [Scheme.Opens.range_ι]
    exact ⟨fun h z e => by_contra fun hz => h ⟨z, hz, e⟩, fun h ⟨z, hz, e⟩ => hz (h z e)⟩
  have hA : ∀ x ∉ O, x ∈ Set.range Y.ι := fun x hx => (hY x).2 fun z e => (cov z).resolve_left (e ▸ hx)
  have hW : ∀ w, p (ι w) ∈ Set.range Y.ι := fun w => (hY _).2 fun z e => ((hι z).1 (sat ι p ι.denseRange z w e)).2
  have hp : ∀ z, p z ∈ Set.range Y.ι ↔ z ∈ D := fun z => ⟨fun h => (hY _).1 h z rfl, fun h => by
    by_cases hz : p z ∈ O
    · obtain ⟨w, rfl⟩ := (hι z).2 ⟨hz, h⟩
      exact hW w
    · exact hA _ hz⟩
  have he : ∀ x, j (h x) = p (ι (t x)) := fun x => by rw [← app2 e, Scheme.Hom.comp_apply]
  have hO : (O : Set X) ⊆ Set.range p := (Dense.open_subset_closure_inter j.denseRange O.isOpen).trans
    (closure_minimal (by
      rintro _ ⟨hv, v, rfl⟩
      obtain ⟨x, rfl⟩ := hj v hv
      exact ⟨_, (he x).symm⟩) p.isClosedMap.isClosed_range)
  obtain ⟨w, hw⟩ : ∃ w, w ≫ Y.ι = ι ≫ p := ⟨_, IsOpenImmersion.lift_fac _ _ (by
    rintro _ ⟨w, rfl⟩
    exact app rfl w ▸ hW w)⟩
  obtain ⟨u, hu⟩ : ∃ u, u ≫ Y.ι = j := ⟨_, IsOpenImmersion.lift_fac _ _ (by
    rintro _ ⟨v, rfl⟩
    by_cases hv : j v ∈ O
    · obtain ⟨x, rfl⟩ := hj v hv
      exact he x ▸ hW _
    · exact hA _ hv)⟩
  have : IsOpenImmersion (w ≫ Y.ι) := hw ▸ inferInstance
  have : IsOpenImmersion (u ≫ Y.ι) := hu ▸ inferInstance
  refine ⟨Y, Y.ι, inferInstance, w, .of_comp _ Y.ι, u, .of_comp _ Y.ι, ⟨Y.ι.isOpenEmbedding.isCompact_iff.2 ?_⟩,
    hw, hu, hp, hA, fun x hx => ?_⟩
  · convert O.isOpen.isClosed_compl.isCompact.union (hD.image p.continuous)
    rw [Set.image_univ]
    ext x
    refine ⟨fun hx => or_iff_not_imp_left.2 fun h => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := hO (not_not.1 h)
      exact ⟨z, (hp z).1 hx, rfl⟩
    · rintro (h | ⟨z, hz, rfl⟩)
      exacts [hA x h, (hp z).2 hz]
  · obtain ⟨z, hz⟩ := hO hx
    obtain ⟨a, rfl⟩ := (hι z).2 ⟨hz ▸ hx, (hp z).1 ⟨x, hz.symm⟩⟩
    exact ⟨a, Y.ι.isOpenEmbedding.injective ((app2 hw a).trans hz)⟩

theorem dom {S X : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {f : X ⟶ S} {U : X.Opens} (k : IsCompact (U : Set X))
    (c : Cpt f U) : IsDominant c.j ∧ CompactSpace c.P := by
  have := quasiSeparatedSpace_of_quasiSeparated c.g
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.1 k
  have := quasiCompact_of_compactSpace c.j
  exact ⟨inferInstance, QuasiCompact.compactSpace_of_compactSpace c.g⟩

theorem mem_le {X : Scheme.{u}} {U V : X.Opens} (e : U ≤ V) (v : V.toScheme) : v ∈ Set.range (X.homOfLE e) ↔ V.ι v ∈ U := by
  refine ⟨?_, fun h => ⟨⟨V.ι v, h⟩, V.ι.isOpenEmbedding.injective (app (X.homOfLE_ι e) _)⟩⟩
  rintro ⟨x, rfl⟩
  rw [app (X.homOfLE_ι e)]; exact x.2

end FlatteningTheory.Join

namespace FlatteningTheory
open Join

theorem rowJoin (hG : RowGraph.{u}) : RowJoin.{u} := by
  intro S X _ _ f _ _ U₁ U₂ k₁ k₂ c₁ c₂ O₁ O₂ A o₁ o₂
  obtain ⟨_, _, hg⟩ := hG S X f U₁ U₂ k₁ k₂ c₁ c₂
  obtain ⟨_, _⟩ := dom k₁ c₁
  obtain ⟨_, _⟩ := dom k₂ c₂
  unfold Op₁ at o₁
  unfold Op₂ at o₂
  have : IsProper (p₁ c₁ c₂) := by unfold p₁; infer_instance
  have : IsProper (p₂ c₁ c₂) := by unfold p₂; infer_instance
  have e : p₁ c₁ c₂ ≫ c₁.g = p₂ c₁ c₂ ≫ c₂.g := by simp only [p₁, p₂, Category.assoc, pullback.condition]
  have t₁ : (gr c₁ c₂).toImage ≫ p₁ c₁ c₂ = X.homOfLE inf_le_left ≫ c₁.j := by
    rw [p₁, Scheme.Hom.toImage_imageι_assoc, gr, pullback.lift_fst]
  have t₂ : (gr c₁ c₂).toImage ≫ p₂ c₁ c₂ = X.homOfLE inf_le_right ≫ c₂.j := by
    rw [p₂, Scheme.Hom.toImage_imageι_assoc, gr, pullback.lift_snd]
  have j₁ : ∀ v, c₁.j v ∈ O₁ ↔ v ∈ Set.range (X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := fun v =>
    (SetLike.ext_iff.1 A.e₁ v).trans (((mem_le _ v).trans (and_iff_right v.2)).symm)
  have j₂ : ∀ v, c₂.j v ∈ O₂ ↔ v ∈ Set.range (X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := fun v =>
    (SetLike.ext_iff.1 A.e₂ v).trans (((mem_le _ v).trans (and_iff_left v.2)).symm)
  have hι : ∀ z, z ∈ Set.range (core c₁ c₂ O₁ O₂).ι ↔ p₁ c₁ c₂ z ∈ O₁ ∧ p₂ c₁ c₂ z ∈ O₂ := fun z => by
    rw [Scheme.Opens.range_ι]; rfl
  obtain ⟨t, ht⟩ : ∃ t, t ≫ (core c₁ c₂ O₁ O₂).ι = (gr c₁ c₂).toImage := ⟨_, IsOpenImmersion.lift_fac _ _ (by
    rintro _ ⟨x, rfl⟩
    rw [hι, app2 t₁, app2 t₂]
    exact ⟨(j₁ _).2 ⟨x, rfl⟩, (j₂ _).2 ⟨x, rfl⟩⟩)⟩
  have : IsDominant (t ≫ (core c₁ c₂ O₁ O₂).ι) := ht ▸ inferInstance
  obtain ⟨Y₁, y₁, _, w₁, _, u₁, _, _, f₁, v₁, q₁, a₁, b₁⟩ := side (p₁ c₁ c₂) (core c₁ c₂ O₁ O₂).ι O₁ (p₂ c₁ c₂ ⁻¹ᵁ O₂)
    (QuasiCompact.isCompact_preimage _ O₂.isOpen A.k₂) A.cov hι c₁.j _ t (ht ▸ t₁) fun v => (j₁ v).1
  obtain ⟨Y₂, y₂, _, w₂, _, u₂, _, _, f₂, v₂, q₂, a₂, b₂⟩ := side (p₂ c₁ c₂) (core c₁ c₂ O₁ O₂).ι O₂ (p₁ c₁ c₂ ⁻¹ᵁ O₁)
    (QuasiCompact.isCompact_preimage _ O₁.isOpen A.k₁) (fun z => (A.cov z).symm) (fun z => (hι z).trans and_comm) c₂.j _ t
    (ht ▸ t₂) fun v => (j₂ v).1
  have E : w₁ ≫ y₁ ≫ c₁.g = w₂ ≫ y₂ ≫ c₂.g := by rw [reassoc_of% f₁, reassoc_of% f₂, e]
  have s₁ : X.homOfLE inf_le_left ≫ u₁ = t ≫ w₁ := by
    rw [← cancel_mono y₁, Category.assoc, Category.assoc, v₁, f₁, reassoc_of% ht, t₁]
  have s₂ : X.homOfLE inf_le_right ≫ u₂ = t ≫ w₂ := by
    rw [← cancel_mono y₂, Category.assoc, Category.assoc, v₂, f₂, reassoc_of% ht, t₂]
  have F : X.homOfLE inf_le_left ≫ u₁ ≫ pushout.inl w₁ w₂ = X.homOfLE inf_le_right ≫ u₂ ≫ pushout.inr w₁ w₂ := by
    rw [reassoc_of% s₁, reassoc_of% s₂, pushout.condition]
  have F' : X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ U₁.ι = X.homOfLE inf_le_right ≫ U₂.ι := by simp
  have := desc_open _ _ _ _ F fun x y h => by
    obtain ⟨w, h1, h2⟩ := exists_of_pushout_inl_eq_inr w₁ w₂ (u₁ x) (u₂ y) (by simpa using h)
    have h1 := (app v₁ x).symm.trans (h1 ▸ app2 f₁ w)
    have h2 := (app v₂ y).symm.trans (h2 ▸ app2 f₂ w)
    obtain ⟨a, ha⟩ := hg _ (.inr (.inr ⟨⟨x, h1⟩, ⟨y, h2⟩⟩))
    exact ⟨a, c₁.j.isOpenEmbedding.injective (by rw [h1, ← ha, app2 t₁]),
      c₂.j.isOpenEmbedding.injective (by rw [h2, ← ha, app2 t₂])⟩
  have := desc_open _ _ _ _ F' fun x y h => by
    obtain ⟨a, rfl⟩ := (mem_le (inf_le_left : U₁ ⊓ U₂ ≤ U₁) x).2 ⟨x.2, h ▸ y.2⟩
    exact ⟨a, rfl, U₂.ι.isOpenEmbedding.injective ((app2 F' a).symm.trans h)⟩
  obtain ⟨k, hk⟩ : ∃ k, k ≫ pushout.desc _ _ F' = (U₁ ⊔ U₂).ι := ⟨_, IsOpenImmersion.lift_fac _ _ (by
    rw [Scheme.Opens.range_ι]
    intro x hx
    obtain h | h := Opens.mem_sup.1 hx
    · exact ⟨_, app (pushout.inl_desc _ _ F') ⟨x, h⟩⟩
    · exact ⟨_, app (pushout.inr_desc _ _ F') ⟨x, h⟩⟩)⟩
  have : IsOpenImmersion (k ≫ pushout.desc _ _ F') := hk ▸ inferInstance
  have := IsOpenImmersion.of_comp k (pushout.desc _ _ F')
  refine ⟨_, k ≫ pushout.desc _ _ F, pushout.desc _ _ E, inferInstance, proper _ (pushout.inl_desc _ _ _)
    (pushout.inr_desc _ _ _) e f₁ f₂ (fun z h h' => (hι z).2 ⟨(q₂ z).1 h', (q₁ z).1 h⟩)
    (fun z => (A.cov z).symm.imp (q₁ z).2 (q₂ z).2) O₁ O₂ a₁ a₂ b₁ b₂, ?_⟩
  rw [← hk, Category.assoc, Category.assoc]
  congr 1
  apply pushout.hom_ext
  · simp only [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, reassoc_of% v₁, c₁.w]
  · simp only [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, reassoc_of% v₂, c₂.w]

end FlatteningTheory
