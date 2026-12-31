import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Open2

lemma dom {A P W U : Scheme.{u}} (j : A ⟶ P) [QuasiCompact j] [IsSchemeTheoreticallyDominant j] (a : W ⟶ P)
    [IsOpenImmersion a] (i : U ⟶ A) [IsOpenImmersion i] (t : U ⟶ W) (e : t ≫ a = i ≫ j)
    (h : ∀ x, j x ∈ Set.range a → x ∈ Set.range i) : t.ker = ⊥ := by
  have h1 : IsSchemeTheoreticallyDominant (pullback.snd j a) := .of_isPullback (IsPullback.of_hasPullback j a)
  have h2 : Set.range (pullback.fst j a) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    exact h _ ⟨pullback.snd j a z, by rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩
  have h3 : IsOpenImmersion.lift i _ h2 ≫ t = pullback.snd j a := by
    rw [← cancel_mono a, Category.assoc, e, IsOpenImmersion.lift_fac_assoc, pullback.condition]
  have h4 := Scheme.Hom.le_ker_comp (IsOpenImmersion.lift i _ h2) t
  rwa [h3, h1.1, le_bot_iff] at h4

lemma dom_toImage {U Q : Scheme.{u}} (γ : U ⟶ Q) : IsSchemeTheoreticallyDominant γ.toImage := by
  have h : (γ.toImage.imageι ≫ γ.imageι).ker ≤ γ.imageι.ker := by
    have := Scheme.Hom.le_ker_comp γ.toImage.toImage (γ.toImage.imageι ≫ γ.imageι)
    rw [Scheme.Hom.toImage_imageι_assoc, Scheme.Hom.toImage_imageι] at this
    exact this.trans (Scheme.IdealSheafData.ker_subschemeι _).ge
  have e : IsClosedImmersion.lift _ _ h ≫ γ.toImage.imageι = 𝟙 _ := by
    rw [← cancel_mono γ.imageι, Category.assoc, IsClosedImmersion.lift_fac, Category.id_comp]
  have := Scheme.Hom.le_ker_comp (IsClosedImmersion.lift _ _ h) γ.toImage.imageι
  rw [e, Scheme.Hom.ker_eq_bot_of_isIso (𝟙 _), le_bot_iff] at this
  exact ⟨(Scheme.IdealSheafData.ker_subschemeι _).symm.trans this⟩

lemma ext {U T Y S : Scheme.{u}} (t : U ⟶ T) (ht : t.ker = ⊥) (g : Y ⟶ S) [IsSeparated g] {p q : T ⟶ Y}
    (e : p ≫ g = q ≫ g) (h : t ≫ p = t ≫ q) : p = q := by
  have h1 : (t ≫ p) ≫ pullback.diagonal g = t ≫ pullback.lift p q e := by
    apply pullback.hom_ext <;> simp [h, pullback.lift_fst, pullback.lift_snd]
  have h2 := Scheme.Hom.le_ker_comp (t ≫ p) (pullback.diagonal g)
  rw [h1, Scheme.Hom.ker_comp, ht, Scheme.IdealSheafData.map_bot] at h2
  have h3 := IsClosedImmersion.lift_fac _ _ h2
  have a := congrArg (· ≫ pullback.fst g g) h3
  have b := congrArg (· ≫ pullback.snd g g) h3
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst, pullback.lift_snd] at a b
  exact a.symm.trans b

lemma res {U W P : Scheme.{u}} (w : W ⟶ P) (t : U ⟶ W) [IsOpenImmersion t] [IsOpenImmersion (t ≫ w)]
    (V : P.Opens) (h : ∀ x, w x ∈ V → x ∈ Set.range t) : IsOpenImmersion (w ∣_ V) := by
  have h2 : Set.range (w ⁻¹ᵁ V).ι ⊆ Set.range t := by
    rintro _ ⟨z, rfl⟩
    exact h _ z.2
  have e := IsOpenImmersion.lift_fac t _ h2
  have : IsOpenImmersion (IsOpenImmersion.lift t _ h2 ≫ t) := by rw [e]; infer_instance
  have := IsOpenImmersion.of_comp (IsOpenImmersion.lift t _ h2) t
  have : IsOpenImmersion (w ∣_ V ≫ V.ι) := by
    rw [morphismRestrict_ι, ← e, Category.assoc]; infer_instance
  exact IsOpenImmersion.of_comp _ V.ι

lemma uniq {S T T' : Scheme.{u}} {I : S.IdealSheafData} {b : T ⟶ S} {b' : T' ⟶ S} (h : IsBlowup I b)
    (h' : IsBlowup I b') : ∃ e : T ⟶ T', IsIso e ∧ e ≫ b' = b := by
  obtain ⟨e, he, -⟩ := h'.univ _ _ h.cartier
  obtain ⟨e', he', -⟩ := h.univ _ _ h'.cartier
  exact ⟨e, ⟨e', (h.univ _ _ h.cartier).unique (by simp [he, he']) (Category.id_comp _),
    (h'.univ _ _ h'.cartier).unique (by simp [he, he']) (Category.id_comp _)⟩, he⟩

lemma fin (hM : RowComap.{u}) (hE : RowExt.{u}) {W P : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
    (w : W ⟶ P) {I : P.IdealSheafData} (hI : FinType I) : FinType (I.comap w) := by
  obtain ⟨K, hK, -, e⟩ := hE W (I.comap w) ⊤ isCompact_univ fun x _ => by
    obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := w x) (U := ⊤) trivial
    obtain ⟨T, hT, hx', hle⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := w ⁻¹ᵁ V) hx
    exact ⟨⟨T, hT⟩, hx', hM P W I w ⟨V, hV⟩ ⟨T, hT⟩ hle ▸ (hI ⟨V, hV⟩).map _⟩
  exact fun V => e V le_top ▸ hK V

variable {S X : Scheme.{u}} {f : X ⟶ S} {U₁ U₂ : X.Opens} {c₁ : Cpt f U₁} {c₂ : Cpt f U₂}
  {O₁ : c₁.P.Opens} {O₂ : c₂.P.Opens}

instance : IsProper (p₁ c₁ c₂) := by unfold p₁; infer_instance
instance : IsProper (p₂ c₁ c₂) := by unfold p₂; infer_instance
instance [CompactSpace S] : CompactSpace c₁.P := QuasiCompact.compactSpace_of_compactSpace c₁.g
instance [QuasiSeparatedSpace S] : QuasiSeparatedSpace c₁.P := quasiSeparatedSpace_of_quasiSeparated c₁.g

lemma m₁ (h : Apart c₁ c₂ O₁ O₂) (x) : c₁.j x ∈ O₁ ↔ x ∈ Set.range (X.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) :=
  ⟨fun hx => ⟨⟨x.1, x.2, h.e₁.le hx⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩, by
    rintro ⟨y, rfl⟩
    exact h.e₁.ge (show _ ∈ U₂ by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact y.2.2)⟩

lemma m₂ (h : Apart c₁ c₂ O₁ O₂) (x) : c₂.j x ∈ O₂ ↔ x ∈ Set.range (X.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) :=
  ⟨fun hx => ⟨⟨x.1, h.e₂.le hx, x.2⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩, by
    rintro ⟨y, rfl⟩
    exact h.e₂.ge (show _ ∈ U₁ by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact y.2.1)⟩

lemma cpt [QuasiSeparatedSpace S] (h : Apart c₁ c₂ O₁ O₂) : CompactSpace (core c₁ c₂ O₁ O₂).toScheme := by
  have := quasiSeparatedSpace_of_quasiSeparated (p₁ c₁ c₂)
  exact isCompact_iff_compactSpace.1 (QuasiSeparatedSpace.inter_isCompact _ _ (p₁ c₁ c₂ ⁻¹ᵁ O₁).2
    ((p₁ c₁ c₂).isCompact_preimage h.k₁) (p₂ c₁ c₂ ⁻¹ᵁ O₂).2 ((p₂ c₁ c₂).isCompact_preimage h.k₂))

lemma sec (h : Apart c₁ c₂ O₁ O₂) : ∃ t : (U₁ ⊓ U₂).toScheme ⟶ (core c₁ c₂ O₁ O₂).toScheme,
    t ≫ (core c₁ c₂ O₁ O₂).ι = (gr c₁ c₂).toImage ∧
    t ≫ (core c₁ c₂ O₁ O₂).ι ≫ p₁ c₁ c₂ = X.homOfLE inf_le_left ≫ c₁.j ∧
    t ≫ (core c₁ c₂ O₁ O₂).ι ≫ p₂ c₁ c₂ = X.homOfLE inf_le_right ≫ c₂.j := by
  have e₁ : (gr c₁ c₂).toImage ≫ p₁ c₁ c₂ = X.homOfLE inf_le_left ≫ c₁.j := by
    rw [p₁, Scheme.Hom.toImage_imageι_assoc, gr, pullback.lift_fst]
  have e₂ : (gr c₁ c₂).toImage ≫ p₂ c₁ c₂ = X.homOfLE inf_le_right ≫ c₂.j := by
    rw [p₂, Scheme.Hom.toImage_imageι_assoc, gr, pullback.lift_snd]
  have r : Set.range (gr c₁ c₂).toImage ⊆ Set.range (core c₁ c₂ O₁ O₂).ι := by
    rintro _ ⟨y, rfl⟩
    refine ⟨⟨(gr c₁ c₂).toImage y, show ((gr c₁ c₂).toImage ≫ p₁ c₁ c₂) y ∈ O₁ from ?_,
      show ((gr c₁ c₂).toImage ≫ p₂ c₁ c₂) y ∈ O₂ from ?_⟩, rfl⟩
    · rw [e₁]; exact (m₁ h _).2 ⟨y, rfl⟩
    · rw [e₂]; exact (m₂ h _).2 ⟨y, rfl⟩
  exact ⟨_, IsOpenImmersion.lift_fac _ _ r, by rw [IsOpenImmersion.lift_fac_assoc, e₁],
    by rw [IsOpenImmersion.lift_fac_assoc, e₂]⟩

end FlatteningTheory.Open2
