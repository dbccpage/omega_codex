import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Ext

variable {S : Scheme.{u}}

theorem shrink {x : S} {W : S.Opens} (h : x ∈ W) : ∃ V : S.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨V, hV, hx, hle⟩ := exists_isAffineOpen_mem_and_subset h
  exact ⟨⟨V, hV⟩, hx, hle⟩

theorem mapI (K : S.IdealSheafData) {U V : S.affineOpens} (h : U.1 ≤ V.1) :
    (K.ideal V).map (S.presheaf.map (homOfLE h).op).hom = K.ideal U := K.map_ideal h

theorem le_of_loc (K P : S.IdealSheafData) (V : S.affineOpens)
    (h : ∀ x ∈ V.1, ∃ V' : S.affineOpens, x ∈ V'.1 ∧ K.ideal V' ≤ P.ideal V') :
    K.ideal V ≤ P.ideal V := by
  rw [V.2.ideal_le_iff]
  intro x hx
  obtain ⟨V', hx', hle⟩ := h x hx
  obtain ⟨T, hxT, hT⟩ := shrink (W := V.1 ⊓ V'.1) ⟨hx, hx'⟩
  have h1 : T.1 ≤ V.1 := hT.trans inf_le_left
  have h2 : T.1 ≤ V'.1 := hT.trans inf_le_right
  rw [← S.presheaf.germ_res (homOfLE h1) x hxT, CommRingCat.hom_comp, ← Ideal.map_map,
    ← Ideal.map_map]
  refine Ideal.map_mono ?_
  rw [mapI K h1, mapI P h1, ← mapI K h2, ← mapI P h2]
  exact Ideal.map_mono hle

theorem push [QuasiSeparatedSpace S] (V : S.affineOpens) (J : Ideal Γ(S, V.1)) :
    ∃ P : S.IdealSheafData, P.ideal V = J ∧ ∀ (K : S.IdealSheafData) (V' : S.affineOpens),
      (∀ x ∈ V'.1, x ∈ V.1 → ∃ T : S.affineOpens, x ∈ T.1 ∧ K.ideal T ≤ P.ideal T) →
      K.ideal V' ≤ P.ideal V' := by
  let g : Spec (.of (Γ(S, V.1) ⧸ J)) ⟶ S :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ V.2.fromSpec
  have hq : QuasiCompact g := inferInstance
  have hV : ∀ y, g y ∈ V.1 := fun y => by
    have : g y ∈ Set.range V.2.fromSpec := ⟨_, rfl⟩
    rwa [V.2.range_fromSpec] at this
  refine ⟨g.ker, ?_, ?_⟩
  · have : g.app V.1 = CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ (Scheme.ΓSpecIso _).inv ≫
        (Spec _).presheaf.map ((Opens.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).base).map
          (eqToHom V.2.fromSpec_preimage_self)).op := by
      rw [Scheme.Hom.comp_app, V.2.fromSpec_app_self, Category.assoc, Scheme.Hom.naturality,
        Scheme.ΓSpecIso_inv_naturality_assoc]
      rfl
    obtain ⟨e, he, this⟩ : ∃ e : CommRingCat.of (Γ(S, V.1) ⧸ J) ⟶ Γ(_, g ⁻¹ᵁ V.1), IsIso e ∧
        g.app V.1 = CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ e := ⟨_, IsIso.comp_isIso'
          (Scheme.ΓSpecIso _).isIso_inv ((Spec _).presheaf.mapIso ((Opens.map _).mapIso
            (eqToIso V.2.fromSpec_preimage_self)).op).isIso_hom, this⟩
    rw [g.ker_apply, this]
    exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk J)
      (ConcreteCategory.bijective_of_isIso e).1).trans Ideal.mk_ker
  · intro K V' h s hs
    rw [g.ker_apply, RingHom.mem_ker]
    refine TopCat.Presheaf.section_ext (Spec (.of (Γ(S, V.1) ⧸ J))).sheaf _ _ _ fun y hy => ?_
    obtain ⟨T, hT, hle⟩ := h _ hy (hV y)
    obtain ⟨T', hxT, hT'⟩ := shrink (W := V'.1 ⊓ T.1) ⟨hy, hT⟩
    have h1 : T'.1 ≤ V'.1 := hT'.trans inf_le_left
    have h2 : T' ≤ T := hT'.trans inf_le_right
    have h3 : K.ideal T' ≤ g.ker.ideal T' := by
      rw [← K.map_ideal h2, ← g.ker.map_ideal h2]; exact Ideal.map_mono hle
    have h4 := h3 (mapI K h1 ▸ Ideal.mem_map_of_mem (S.presheaf.map (homOfLE h1).op).hom hs)
    rw [g.ker_apply, RingHom.mem_ker] at h4
    have h5 := Scheme.Hom.germ_stalkMap_apply g V'.1 y hy s
    have h6 := Scheme.Hom.germ_stalkMap_apply g T'.1 y hxT (S.presheaf.map (homOfLE h1).op s)
    rw [S.presheaf.germ_res_apply, h5] at h6
    erw [h4] at h6
    rw [map_zero] at h6
    exact h6.trans (map_zero _).symm

theorem fg_lift {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A)
    (h : (I.map φ).FG) : ∃ J ≤ I, J.FG ∧ I.map φ ≤ J.map φ := by
  classical
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h
  obtain ⟨t', ht', rfl⟩ := Finset.subset_set_image_iff.1 ht
  refine ⟨Ideal.span t', Ideal.span_le.2 ht', ⟨t', rfl⟩, ?_⟩
  rw [Ideal.map_span, ← Finset.coe_image]
  exact le_of_eq he

theorem fg_res (K : S.IdealSheafData) {x : S} {W : S.Opens} (hW : x ∈ W)
    (h : ∃ V : S.affineOpens, x ∈ V.1 ∧ (K.ideal V).FG) :
    ∃ V : S.affineOpens, x ∈ V.1 ∧ V.1 ≤ W ∧ (K.ideal V).FG := by
  obtain ⟨V, hx, hV⟩ := h
  obtain ⟨T, hxT, hT⟩ := shrink (W := V.1 ⊓ W) ⟨hx, hW⟩
  have h1 : T ≤ V := hT.trans inf_le_left
  exact ⟨T, hxT, hT.trans inf_le_right, K.map_ideal h1 ▸ hV.map _⟩

theorem step [QuasiSeparatedSpace S] (K : S.IdealSheafData) (W : S.Opens)
    (hW : IsCompact (W : Set S)) (h : ∀ x ∈ W, ∃ V : S.affineOpens, x ∈ V.1 ∧ (K.ideal V).FG)
    (V : S.affineOpens) : ∃ K' ≤ K, (K'.ideal V).FG ∧
      ∀ V' : S.affineOpens, V'.1 ≤ W → K'.ideal V' = K.ideal V' := by
  have hc : IsCompact ((V.1 : Set S) ∩ W) :=
    QuasiSeparatedSpace.inter_isCompact _ _ V.1.2 V.2.isCompact W.2 hW
  have : ∀ x : ((V.1 : Set S) ∩ W : Set S), ∃ (T : S.affineOpens) (J : Ideal Γ(S, V.1)),
      x.1 ∈ T.1 ∧ J ≤ K.ideal V ∧ J.FG ∧
      ∀ P : S.IdealSheafData, J ≤ P.ideal V → K.ideal T ≤ P.ideal T := by
    intro x
    obtain ⟨T, hx, hT, hfg⟩ := fg_res K x.2.1 (h _ x.2.2)
    have h1 : T ≤ V := hT
    rw [← K.map_ideal h1] at hfg
    obtain ⟨J, hJ, hf, hle⟩ := fg_lift _ _ hfg
    refine ⟨T, J, hx, hJ, hf, fun P hP => ?_⟩
    rw [← K.map_ideal h1, ← P.map_ideal h1]
    exact hle.trans (Ideal.map_mono hP)
  choose T J hx hJ hf hP using this
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => ((T x).1 : Set S)) (fun x => (T x).1.2)
    fun x hx' => Set.mem_iUnion.2 ⟨⟨x, hx'⟩, hx _⟩
  obtain ⟨P, hPV, hPl⟩ := push V (t.sup J)
  refine ⟨K ⊓ P, inf_le_left, ?_, fun V' hV' => ?_⟩
  · rw [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, hPV,
      inf_eq_right.2 (Finset.sup_le fun x _ => hJ x)]
    exact Submodule.fg_finset_sup _ _ fun x _ => hf x
  · rw [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
    refine hPl K V' fun x hx1 hx2 => ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht ⟨hx2, hV' hx1⟩)
    exact ⟨T y, hxy, hP y P (hPV ▸ Finset.le_sup (f := J) hy)⟩

end FlatteningTheory.Ext

namespace FlatteningTheory

theorem rowExt : RowExt.{u} := by
  intro S _ _ K W hW h
  have key : ∃ K' ≤ K, (∀ V : S.affineOpens, V.1 ≤ W → K'.ideal V = K.ideal V) ∧
      ∀ x ∈ W ⊔ ⊤, ∃ V : S.affineOpens, x ∈ V.1 ∧ (K'.ideal V).FG := by
    refine compact_open_induction_on (P := fun T => ∃ K' ≤ K,
      (∀ V : S.affineOpens, V.1 ≤ W → K'.ideal V = K.ideal V) ∧
      ∀ x ∈ W ⊔ T, ∃ V : S.affineOpens, x ∈ V.1 ∧ (K'.ideal V).FG) ⊤ isCompact_univ
      ⟨K, le_rfl, fun _ _ => rfl, by simpa using h⟩ ?_
    rintro T hT V ⟨K', hK', he, hf⟩
    obtain ⟨K₁, h1, h2, h3⟩ := Ext.step K' (W ⊔ T) (hW.union hT) hf V
    refine ⟨K₁, h1.trans hK', fun V' hV' => (h3 V' (hV'.trans le_sup_left)).trans (he V' hV'),
      fun x hx => ?_⟩
    rw [← sup_assoc] at hx
    rcases Opens.mem_sup.1 hx with hx | hx
    · obtain ⟨V', h4, h5, h6⟩ := Ext.fg_res K' hx (hf x hx)
      exact ⟨V', h4, (h3 V' h5).symm ▸ h6⟩
    · exact ⟨V, hx, h2⟩
  obtain ⟨K', h1, h2, h3⟩ := key
  refine ⟨K', fun V => ?_, h1, h2⟩
  obtain ⟨K₁, -, h4, h5⟩ := Ext.step K' V.1 V.2.isCompact (fun x _ => h3 x (by simp)) V
  exact h5 V le_rfl ▸ h4

end FlatteningTheory
