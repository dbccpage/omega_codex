import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.PieceGlue

variable {S : Scheme.{u}} {I : S.IdealSheafData} {ι : Type u} {T : ι → Scheme.{u}}

structure Idx (t : ∀ i, T i ⟶ S) : Type u where
  i : ι
  U : (T i).Opens

variable {t : ∀ i, T i ⟶ S}

noncomputable abbrev Idx.d (k : Idx t) : k.U.toScheme ⟶ S := k.U.ι ≫ t k.i

noncomputable instance : Category.{u} (Idx t) where
  Hom k l := {h : k.U.toScheme ⟶ l.U.toScheme // h ≫ l.d = k.d}
  id k := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

noncomputable def F (t : ∀ i, T i ⟶ S) : Idx t ⥤ Scheme.{u} where
  obj k := k.U.toScheme
  map f := f.1

lemma isCartier_comap_openImmersion_comp (hC : CartierLocalCriterion.{u}) {Y Z : Scheme.{u}} {g : Y ⟶ S} (hg : IsCartier (I.comap g))
    (j : Z ⟶ Y) [IsOpenImmersion j] : IsCartier (I.comap (j ≫ g)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact (hC Y _).2.1 Z j hg

lemma piece (hO : RowPieceOpen.{u}) (ht : ∀ i, Piece I (t i)) (k : Idx t) : Piece I k.d :=
  (hO _ _ _ I _ _ (ht k.i)).2 inferInstance

lemma meet (hC : CartierLocalCriterion.{u}) (hO : RowPieceOpen.{u}) (ht : ∀ i, Piece I (t i)) {k l : Idx t}
    {Y : Scheme.{u}} (h₁ : Y ⟶ k.U) (h₂ : Y ⟶ l.U) (hc : IsCartier (I.comap (h₁ ≫ k.d)))
    (e : h₂ ≫ l.d = h₁ ≫ k.d) (y : Y) :
    ∃ (m : Idx t) (e₁ : m ⟶ k) (e₂ : m ⟶ l) (W : Y.Opens) (s : W.toScheme ⟶ m.U), y ∈ W ∧
      s ≫ e₁.1 = W.ι ≫ h₁ ∧ s ≫ e₂.1 = W.ι ≫ h₂ := by
  obtain ⟨W, hW, h', hh'⟩ := (piece hO ht l).near (T k.i) Y (t k.i) (h₁ ≫ k.U.ι) h₂
    (ht k.i).cartier (by simpa using hc) (by simpa using e) y
  let s : ((h₁ ≫ k.U.ι) ⁻¹ᵁ W).toScheme ⟶ (W ⊓ k.U).toScheme :=
    IsOpenImmersion.lift (W ⊓ k.U).ι (Scheme.Opens.ι _ ≫ h₁ ≫ k.U.ι) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact ⟨z.2, (h₁ z.1).2⟩)
  have hs : s ≫ (W ⊓ k.U).ι = Scheme.Opens.ι _ ≫ h₁ ≫ k.U.ι := IsOpenImmersion.lift_fac _ _ _
  have h2 : ((T k.i).homOfLE (inf_le_left : W ⊓ k.U ≤ W) ≫ h') ≫ l.d = (W ⊓ k.U).ι ≫ t k.i := by
    rw [Category.assoc, hh', Scheme.homOfLE_ι_assoc]
  refine ⟨⟨k.i, W ⊓ k.U⟩, ⟨(T k.i).homOfLE inf_le_right, Scheme.homOfLE_ι_assoc _ _ _⟩,
    ⟨_, h2⟩, _, s, hW, ?_, ?_⟩
  · rw [← cancel_mono k.U.ι, Category.assoc, Scheme.homOfLE_ι, hs, Category.assoc]
  · symm
    refine (piece hO ht l).uniq _ _ _ ?_ ?_
    · rw [Category.assoc, e]; exact isCartier_comap_openImmersion_comp hC hc _
    · rw [Category.assoc, e, Category.assoc, h2, reassoc_of% hs]

end FlatteningTheory.PieceGlue

namespace FlatteningTheory
open PieceGlue

theorem rowPieceGlue (hO : RowPieceOpen.{u}) (hC : CartierLocalCriterion.{u}) : RowPieceGlue.{u} := by
  intro S I ι T t ht hcov
  have hop : ∀ {k l : Idx t} (f : k ⟶ l), IsOpenImmersion ((F t).map f) := fun {k l} f =>
    (hO _ _ _ I l.d f.1 (piece hO ht l)).1 ((congrArg (Piece I) f.2).mpr (piece hO ht k))
  have : Quiver.IsThin (Idx t) := fun k l => ⟨fun f g => Subtype.ext
    ((piece hO ht l).uniq _ _ _ ((congrArg (Piece I) f.2).mpr (piece hO ht k)).cartier
      (f.2.trans g.2.symm))⟩
  have : (F t ⋙ Scheme.forget).IsLocallyDirected := ⟨fun {i j k} fi fj xi xj e => by
    have : IsOpenImmersion fj.1 := hop fj
    obtain ⟨y, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback (f := fi.1) (g := fj.1) xi xj e
    obtain ⟨m, e₁, e₂, W, s, hy, h₁, h₂⟩ := meet hC hO ht (pullback.fst fi.1 fj.1)
      (pullback.snd fi.1 fj.1) (isCartier_comap_openImmersion_comp hC (piece hO ht i).cartier _)
      ((congrArg (_ ≫ ·) fj.2.symm).trans ((pullback.condition_assoc _).symm.trans
        (congrArg (_ ≫ ·) fi.2))) y
    exact ⟨m, e₁, e₂, s ⟨y, hy⟩, congr($h₁ ⟨y, hy⟩), congr($h₂ ⟨y, hy⟩)⟩⟩
  let c : ∀ k : Idx t, k.U.toScheme ⟶ colimit (F t) := fun k => colimit.ι (F t) k
  have hco : ∀ k, IsOpenImmersion (c k) := fun k =>
    inferInstanceAs (IsOpenImmersion (colimit.ι (F t) k))
  have hsurj : ∀ x, ∃ k y, c k y = x := Scheme.IsLocallyDirected.ι_jointly_surjective (F t)
  have hw : ∀ {k l : Idx t} (f : k ⟶ l), f.1 ≫ c l = c k := fun f => colimit.w (F t) f
  obtain ⟨b, hb⟩ : ∃ b : colimit (F t) ⟶ S, ∀ k, c k ≫ b = k.d :=
    ⟨colimit.desc (F t) ⟨S, fun k => k.d, fun k l f => f.2.trans (Category.comp_id _).symm⟩,
      fun k => colimit.ι_desc _ k⟩
  clear_value c
  generalize colimit (F t) = S' at c hco hsurj hw b hb
  have hU : ∀ {k l : Idx t} {Y : Scheme.{u}} (h₁ : Y ⟶ k.U) (h₂ : Y ⟶ l.U),
      IsCartier (I.comap (h₁ ≫ k.d)) → h₂ ≫ l.d = h₁ ≫ k.d → h₁ ≫ c k = h₂ ≫ c l := by
    intro k l Y h₁ h₂ hc e
    refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨m, e₁, e₂, W, s, hy, h₁, h₂⟩ := meet hC hO ht h₁ h₂ hc e y
    exact ⟨W, hy, by rw [← reassoc_of% h₁, ← reassoc_of% h₂, hw, hw]⟩
  have huniq : ∀ (Y : Scheme.{u}) (h h' : Y ⟶ S'), IsCartier (I.comap (h ≫ b)) →
      h ≫ b = h' ≫ b → h = h' := by
    intro Y h h' hc e
    refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨k, z, hz⟩ := hsurj (h y)
    obtain ⟨l, z', hz'⟩ := hsurj (h' y)
    let W : Y.Opens := h ⁻¹ᵁ (c k).opensRange ⊓ h' ⁻¹ᵁ (c l).opensRange
    have f₁ := IsOpenImmersion.lift_fac (c k) (W.ι ≫ h) (by rintro _ ⟨w, rfl⟩; exact w.2.1)
    have f₂ := IsOpenImmersion.lift_fac (c l) (W.ι ≫ h') (by rintro _ ⟨w, rfl⟩; exact w.2.2)
    refine ⟨W, ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩, f₁.symm.trans ((hU _ _ ?_ ?_).trans f₂)⟩
    · rw [← hb, reassoc_of% f₁]; exact isCartier_comap_openImmersion_comp hC hc _
    · rw [← hb, ← hb, reassoc_of% f₁, reassoc_of% f₂, e]
  refine ⟨S', b, (hC S' _).2.2 fun y => ?_, fun Y g hg => ?_⟩
  · obtain ⟨k, z, hz⟩ := hsurj y
    refine ⟨_, c k, hco k, ⟨z, hz⟩, ?_⟩
    rw [← Scheme.IdealSheafData.comap_comp, hb]
    exact (piece hO ht k).cartier
  have hloc : ∀ y : Y, ∃ W : Y.Opens, y ∈ W ∧ ∃ h : W.toScheme ⟶ S', h ≫ b = W.ι ≫ g := by
    intro y
    obtain ⟨i, W, hy, h, hh⟩ := hcov Y g hg y
    refine ⟨W, hy, h ≫ (T i).topIso.inv ≫ c ⟨i, ⊤⟩, ?_⟩
    rw [Category.assoc, Category.assoc, hb, ← hh]
    exact congrArg (h ≫ ·) ((T i).topIso.inv_hom_id_assoc (t i))
  choose W hW h hh using hloc
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => (W y).toScheme) (fun y => (W y).ι)
    (fun y => ⟨y, ⟨y, hW y⟩, rfl⟩)
  have hcomp : ∀ x y : Y, pullback.fst (W x).ι (W y).ι ≫ h x =
      pullback.snd (W x).ι (W y).ι ≫ h y := fun x y => huniq _ _ _
    (by rw [Category.assoc, hh]; exact isCartier_comap_openImmersion_comp hC (isCartier_comap_openImmersion_comp hC hg _) _)
    (by rw [Category.assoc, Category.assoc, hh, hh, pullback.condition_assoc])
  have hG : Scheme.Cover.glueMorphisms 𝒰 h hcomp ≫ b = g :=
    Scheme.Cover.hom_ext 𝒰 _ _ fun y => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) (Scheme.Cover.ι_glueMorphisms 𝒰 h hcomp y)).trans (hh y))
  exact ⟨_, hG, fun h' e => huniq _ _ _ (e ▸ hg) (e.trans hG.symm)⟩

end FlatteningTheory
