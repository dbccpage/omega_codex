import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory Limits MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceDiagramSums

universe v u v' u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

theorem preservesCoproducts (L : C ⥤ D) (W : MorphismProperty C) (hW : W.IsInvertedBy L) [L.EssSurj]
    (J : Type) [HasColimitsOfShape (Discrete J) C]
    (hsum : ∀ {A B : J → C} (f : ∀ j, A j ⟶ B j), (∀ j, W (f j)) → W (Limits.Sigma.map f))
    (roof : ∀ {X Y : C} (φ : L.obj X ⟶ L.obj Y), ∃ (Z : C) (f : X ⟶ Z) (s : Y ⟶ Z), W s ∧ φ ≫ L.map s = L.map f)
    (homot : ∀ {X Y : C} (f g : X ⟶ Y), L.map f = L.map g → ∃ (A Z : C) (i j : X ⟶ A) (r : A ⟶ X) (s : Y ⟶ Z) (h : A ⟶ Z),
      i ≫ r = 𝟙 X ∧ j ≫ r = 𝟙 X ∧ W r ∧ W s ∧ i ≫ h = f ≫ s ∧ j ≫ h = g ≫ s) :
    PreservesColimitsOfShape (Discrete J) L := by
  have key : ∀ (F : J → C) (Y : C) (φ : ∀ j, L.obj (F j) ⟶ L.obj Y),
      ∃! ψ : L.obj (∐ F) ⟶ L.obj Y, ∀ j, L.map (Limits.Sigma.ι F j) ≫ ψ = φ j := by
    intro F Y φ
    choose Z f s hs hφ using fun j => roof (φ j)
    have := hW _ (hsum s hs)
    let ψ : L.obj (∐ F) ⟶ L.obj Y :=
      L.map (Limits.Sigma.map f) ≫ inv (L.map (Limits.Sigma.map s)) ≫ L.map (Limits.Sigma.desc fun _ => 𝟙 Y)
    have hψ : ∀ j, L.map (Limits.Sigma.ι F j) ≫ ψ = φ j := fun j => by
      have h2 : L.map (Limits.Sigma.ι F j ≫ Limits.Sigma.map f) ≫ inv (L.map (Limits.Sigma.map s)) =
          φ j ≫ L.map (Limits.Sigma.ι (fun _ => Y) j) := by
        rw [IsIso.comp_inv_eq, Category.assoc, ← L.map_comp, Limits.Sigma.ι_map, Limits.Sigma.ι_map, L.map_comp,
          L.map_comp, ← hφ, Category.assoc]
      simp only [ψ]
      rw [← L.map_comp_assoc, reassoc_of% h2, ← L.map_comp, Limits.Sigma.ι_desc, L.map_id, Category.comp_id]
    refine ⟨ψ, hψ, fun ψ' hψ' => ?_⟩
    obtain ⟨Z1, f1, s1, hs1, e1⟩ := roof ψ
    obtain ⟨Z2, f2, s2, hs2, e2⟩ := roof (ψ' ≫ L.map s1)
    have := hW _ hs1
    have := hW _ hs2
    suffices hfg : L.map (f1 ≫ s2) = L.map f2 by
      rw [← cancel_mono (L.map s1), ← cancel_mono (L.map s2), e2, e1, ← hfg, L.map_comp]
    have hj : ∀ j, L.map (Limits.Sigma.ι F j ≫ f1 ≫ s2) = L.map (Limits.Sigma.ι F j ≫ f2) := fun j => by
      simp only [L.map_comp, ← e1, ← e2]
      rw [Category.assoc ψ', Category.assoc ψ, reassoc_of% (hψ j), reassoc_of% (hψ' j)]
    choose A Z' i i' r t h hi hi' hr ht hh hh' using fun j => homot _ _ (hj j)
    have := hW _ (hsum r hr)
    have := hW _ (hsum t ht)
    have eI : L.map (Limits.Sigma.map i) = L.map (Limits.Sigma.map i') := by
      rw [← cancel_mono (L.map (Limits.Sigma.map r)), ← L.map_comp, ← L.map_comp]
      congr 1
      apply Limits.Sigma.hom_ext
      intro j
      simp [reassoc_of% (hi j), reassoc_of% (hi' j)]
    have c1 : Limits.Sigma.map (fun j => Limits.Sigma.ι F j ≫ f1 ≫ s2) ≫ Limits.Sigma.map t =
        Limits.Sigma.map i ≫ Limits.Sigma.map h := by
      apply Limits.Sigma.hom_ext; intro j; simp [reassoc_of% (hh j)]
    have c2 : Limits.Sigma.map (fun j => Limits.Sigma.ι F j ≫ f2) ≫ Limits.Sigma.map t =
        Limits.Sigma.map i' ≫ Limits.Sigma.map h := by
      apply Limits.Sigma.hom_ext; intro j; simp [reassoc_of% (hh' j)]
    have e : L.map (Limits.Sigma.map (fun j => Limits.Sigma.ι F j ≫ f1 ≫ s2)) =
        L.map (Limits.Sigma.map (fun j => Limits.Sigma.ι F j ≫ f2)) := by
      rw [← cancel_mono (L.map (Limits.Sigma.map t)), ← L.map_comp, ← L.map_comp, c1, c2, L.map_comp, L.map_comp, eI]
    have d1 : Limits.Sigma.map (fun j => Limits.Sigma.ι F j ≫ f1 ≫ s2) ≫ Limits.Sigma.desc (fun _ => 𝟙 Z2) = f1 ≫ s2 := by
      apply Limits.Sigma.hom_ext; intro j; simp
    have d2 : Limits.Sigma.map (fun j => Limits.Sigma.ι F j ≫ f2) ≫ Limits.Sigma.desc (fun _ => 𝟙 Z2) = f2 := by
      apply Limits.Sigma.hom_ext; intro j; simp
    rw [← d1, ← d2, L.map_comp, e, ← L.map_comp]
  have hc : ∀ F : J → C, PreservesColimit (Discrete.functor F) L := fun F => by
    refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct F) ?_
    refine (isColimitMapCoconeCofanMkEquiv L F _).symm ?_
    choose desc fac uniq using fun t : Cofan (fun j => L.obj (F j)) =>
      key F (L.objPreimage t.pt) (fun j => t.inj j ≫ (L.objObjPreimageIso t.pt).inv)
    refine mkCofanColimit _ (fun t => desc t ≫ (L.objObjPreimageIso t.pt).hom) (fun t j => ?_) (fun t m hm => ?_)
    · simp only [Cofan.mk_pt, cofan_mk_inj]
      rw [← Category.assoc, fac t j]
      simp
    · rw [← Iso.comp_inv_eq]
      refine uniq t _ fun j => ?_
      have hm' := hm j
      simp only [cofan_mk_inj] at hm'
      rw [← Category.assoc, hm']
  exact preservesColimitsOfShape_of_discrete L

variable [HasBinaryCoproducts D] [HasZeroMorphisms D]

theorem preadditive_of_delta (δ : ∀ A : D, A ⟶ A ⨿ A)
    (nat : ∀ {A B : D} (f : A ⟶ B), f ≫ δ B = δ A ≫ coprod.map f f)
    (dl : ∀ A : D, δ A ≫ coprod.desc (𝟙 A) 0 = 𝟙 A) (dr : ∀ A : D, δ A ≫ coprod.desc 0 (𝟙 A) = 𝟙 A)
    (sh : ∀ A : D, IsIso (coprod.desc (δ A) (coprod.inr : A ⟶ A ⨿ A))) : Nonempty (Preadditive D) := by
  let add : ∀ {A B : D}, (A ⟶ B) → (A ⟶ B) → (A ⟶ B) := fun {A B} f g => δ A ≫ coprod.desc f g
  have addC : ∀ {A B B' : D} (f g : A ⟶ B) (h : B ⟶ B'), add f g ≫ h = add (f ≫ h) (g ≫ h) := fun f g h => by
    simp [add]
  have compA : ∀ {A' A B : D} (h : A' ⟶ A) (f g : A ⟶ B), h ≫ add f g = add (h ≫ f) (h ≫ g) := fun h f g => by
    simp only [add]
    rw [← Category.assoc, nat h, Category.assoc, coprod.map_desc]
  have addZ : ∀ {A B : D} (f : A ⟶ B), add f 0 = f := fun {A B} f => by
    have := (dl A) =≫ f
    simpa [add] using this
  have zAdd : ∀ {A B : D} (f : A ⟶ B), add 0 f = f := fun {A B} f => by
    have := (dr A) =≫ f
    simpa [add] using this
  have ic : ∀ {A B : D} (a b c d : A ⟶ B), add (add a b) (add c d) = add (add a c) (add b d) := fun {A B} a b c d => by
    have h : coprod.desc (add a b) (add c d) = add (coprod.desc a c) (coprod.desc b d) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, compA, coprod.inl_desc, coprod.inl_desc]
      · rw [coprod.inr_desc, compA, coprod.inr_desc, coprod.inr_desc]
    change δ A ≫ coprod.desc (add a b) (add c d) = _
    rw [h, compA]
  have comm : ∀ {A B : D} (a b : A ⟶ B), add a b = add b a := fun {A B} a b => by
    have := ic 0 a b 0
    simpa only [zAdd, addZ] using this
  have assoc : ∀ {A B : D} (a b c : A ⟶ B), add (add a b) c = add a (add b c) := fun {A B} a b c => by
    have := ic a b 0 c
    simpa only [zAdd, addZ] using this
  have neg : ∀ A : D, ∃ n : A ⟶ A, add n (𝟙 A) = 0 := fun A => by
    have := sh A
    let σ := coprod.desc (δ A) (coprod.inr : A ⟶ A ⨿ A)
    have h1 : δ A ≫ inv σ = coprod.inl := by rw [IsIso.comp_inv_eq]; exact (coprod.inl_desc _ _).symm
    have h2 : coprod.inr ≫ inv σ = (coprod.inr : A ⟶ A ⨿ A) := by rw [IsIso.comp_inv_eq]; exact (coprod.inr_desc _ _).symm
    have hd : δ A = add coprod.inl coprod.inr := by simp [add]
    rw [hd, addC, h2] at h1
    have := h1 =≫ coprod.desc (0 : A ⟶ A) (𝟙 A)
    rw [addC] at this
    simp only [coprod.inl_desc, coprod.inr_desc] at this
    exact ⟨_, this⟩
  choose n hn using neg
  exact ⟨{
    homGroup := fun A B =>
      { add := add
        zero := 0
        neg := fun f => n A ≫ f
        nsmul := @nsmulRec _ ⟨(0 : A ⟶ B)⟩ ⟨add⟩
        zsmul := @zsmulRec _ ⟨(0 : A ⟶ B)⟩ ⟨add⟩ ⟨fun f => n A ≫ f⟩ (@nsmulRec _ ⟨(0 : A ⟶ B)⟩ ⟨add⟩)
        add_assoc := assoc
        zero_add := zAdd
        add_zero := addZ
        add_comm := comm
        neg_add_cancel := fun f => by
          change add (n A ≫ f) f = 0
          have := (hn A) =≫ f
          simpa [addC] using this }
    add_comp := fun _ _ _ f f' g => addC f f' g
    comp_add := fun _ _ _ f g g' => compA f g g' }⟩

theorem preadditive_of_roofs [HasBinaryCoproducts C] (L : C ⥤ D) [L.EssSurj]
    [PreservesColimitsOfShape (Discrete WalkingPair) L]
    (W : MorphismProperty C) (hW : W.IsInvertedBy L)
    (roof : ∀ {X Y : C} (φ : L.obj X ⟶ L.obj Y), ∃ (Z : C) (f : X ⟶ Z) (s : Y ⟶ Z), W s ∧ φ ≫ L.map s = L.map f)
    (δ : ∀ X : C, L.obj X ⟶ L.obj (X ⨿ X))
    (nat : ∀ {X Y : C} (f : X ⟶ Y), L.map f ≫ δ Y = δ X ≫ L.map (coprod.map f f))
    (dl : ∀ X : C, δ X ≫ inv (coprodComparison L X X) ≫ coprod.desc (𝟙 _) 0 = 𝟙 _)
    (dr : ∀ X : C, δ X ≫ inv (coprodComparison L X X) ≫ coprod.desc 0 (𝟙 _) = 𝟙 _)
    (sh : ∀ (X : C) (τ : L.obj (X ⨿ X) ⟶ L.obj (X ⨿ X)), L.map coprod.inl ≫ τ = δ X →
      L.map coprod.inr ≫ τ = L.map coprod.inr → IsIso τ) : Nonempty (Preadditive D) := by
  let d : ∀ X : C, L.obj X ⟶ L.obj X ⨿ L.obj X := fun X => δ X ≫ inv (coprodComparison L X X)
  have natQ : ∀ {X Y : C} (f : X ⟶ Y), L.map f ≫ d Y = d X ≫ coprod.map (L.map f) (L.map f) := fun {X Y} f => by
    simp only [d]
    rw [← Category.assoc, nat, Category.assoc, Category.assoc, coprodComparison_inv_natural]
  have natD : ∀ {X Y : C} (φ : L.obj X ⟶ L.obj Y), φ ≫ d Y = d X ≫ coprod.map φ φ := fun {X Y} φ => by
    obtain ⟨Z, f, s, hs, e⟩ := roof φ
    have := hW _ hs
    rw [← cancel_mono (coprod.map (L.map s) (L.map s)), Category.assoc, ← natQ, ← Category.assoc, e, natQ,
      Category.assoc (d X), coprod.map_map, e]
  let o := fun A : D => L.objObjPreimageIso A
  refine preadditive_of_delta (fun A => (o A).inv ≫ d _ ≫ coprod.map (o A).hom (o A).hom) (fun {A B} f => ?_)
    (fun A => ?_) (fun A => ?_) (fun A => ?_)
  · have h := natD ((o A).hom ≫ f ≫ (o B).inv)
    rw [← cancel_epi (o A).hom]
    simp only [Category.assoc, coprod.map_map, Iso.hom_inv_id_assoc] at h ⊢
    rw [reassoc_of% h, coprod.map_map]
    simp
  · have h : d (L.objPreimage A) ≫ coprod.desc (𝟙 _) 0 = 𝟙 _ := by simpa [d] using dl (L.objPreimage A)
    have h' := h =≫ (o A).hom
    rw [Category.assoc, coprod.desc_comp, Category.id_comp, zero_comp] at h'
    simp [coprod.map_desc, h']
  · have h : d (L.objPreimage A) ≫ coprod.desc 0 (𝟙 _) = 𝟙 _ := by simpa [d] using dr (L.objPreimage A)
    have h' := h =≫ (o A).hom
    rw [Category.assoc, coprod.desc_comp, Category.id_comp, zero_comp] at h'
    simp [coprod.map_desc, h']
  · let X := L.objPreimage A
    let c := coprodComparison L X X
    have ci : L.map coprod.inl ≫ inv c = coprod.inl := by
      rw [IsIso.comp_inv_eq]; exact (coprod.inl_desc _ _).symm
    have cr : L.map coprod.inr ≫ inv c = coprod.inr := by
      rw [IsIso.comp_inv_eq]; exact (coprod.inr_desc _ _).symm
    have := sh X (inv c ≫ coprod.desc (δ X) (L.map coprod.inr)) (by rw [reassoc_of% ci, coprod.inl_desc]) (by rw [reassoc_of% cr, coprod.inr_desc])
    have hσ : IsIso (coprod.desc (d X) (coprod.inr : L.obj X ⟶ L.obj X ⨿ L.obj X)) := by
      have : coprod.desc (d X) (coprod.inr : L.obj X ⟶ L.obj X ⨿ L.obj X) =
          c ≫ (inv c ≫ coprod.desc (δ X) (L.map coprod.inr)) ≫ inv c := by
        rw [Category.assoc, IsIso.hom_inv_id_assoc, coprod.desc_comp, cr]
      rw [this]; infer_instance
    have key : coprod.desc ((o A).inv ≫ d X ≫ coprod.map (o A).hom (o A).hom) (coprod.inr : A ⟶ A ⨿ A) =
        coprod.map (o A).inv (o A).inv ≫ coprod.desc (d X) coprod.inr ≫ coprod.map (o A).hom (o A).hom := by
      apply coprod.hom_ext <;> simp [X]
    rw [key]; infer_instance

end ArtinAllFields.GammaSpaceDiagramSums
