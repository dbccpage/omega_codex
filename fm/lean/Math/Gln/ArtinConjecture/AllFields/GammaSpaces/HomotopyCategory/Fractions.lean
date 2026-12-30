import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.GammaSpaceHomotopyCategory.LeftFractions
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.GammaSpaceHomotopyCategory.WeakEquivalences
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.GammaSpaceHomotopyCategory.SphericalChainMaps
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.GammaSpaceHomotopyCategory.WeakPushout
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopySums.SumsOnChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopySums.PreadditiveLocalization
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.MappingCylinder.Cylinder
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.BrownLocalization.GammaSpacePushout
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (p : ℕ) [Fact p.Prime] {I : Type} [SmallCategory I]

instance : (stableHomologyEquivalences p I).HasTwoOutOfThreeProperty := ArtinAllFieldsProofs.GammaSpaceWeakPushout.stableHomologyEquivalences_hasTwoOutOfThreeProperty p I
instance : (stableHomologyEquivalences p I).ContainsIdentities := ArtinAllFieldsProofs.GammaSpaceWeakPushout.stableHomologyEquivalences_containsIdentities p I

theorem exists_cylinder {X Y : I ⥤ GSp} (f : X ⟶ Y) : ∃ (Z : I ⥤ GSp) (i : X ⟶ Z) (j : Y ⟶ Z) (r : Z ⟶ Y),
    Mono (coprod.desc i j) ∧ i ≫ r = f ∧ j ≫ r = 𝟙 Y ∧ ∀ a, IsEqv ℤ (r.app a) :=
  ArtinAllFieldsProofs.GammaSpaceMappingCylinder.exists_cylinder f

variable {p}

@[simp] theorem chMap_map {X Y : I ⥤ GSp} (f : X ⟶ Y) : chMap ((toHo p I).map f) = (chD _ I).map f := by
  have key : ∀ {G : (I ⥤ GSp) ⥤ D (ZMod p) I} (h : toHo p I ⋙ homotopyChains p I = G),
      conjMap (eqToIso h) ((toHo p I).map f) = G.map f := by
    intro G h; subst h; simp [conjMap]
  exact key (Localization.Construction.fac _ _)

theorem exists_roof {X Y : I ⥤ GSp} (φ : (toHo p I).obj X ⟶ (toHo p I).obj Y) : ∃ (Z : I ⥤ GSp) (f : X ⟶ Z) (s : Y ⟶ Z),
    Mono (coprod.desc f s) ∧ stableHomologyEquivalences p I s ∧ φ ≫ (toHo p I).map s = (toHo p I).map f :=
  ArtinAllFieldsProofs.GammaSpaceWeakPushout.exists_monic_roof (fun f => exists_cylinder f) φ

theorem toHo_map_eq_iff {X Y : I ⥤ GSp} (f g : X ⟶ Y) : (toHo p I).map f = (toHo p I).map g ↔
    ∃ (C Z : I ⥤ GSp) (i j : X ⟶ C) (r : C ⟶ X) (s : Y ⟶ Z) (h : C ⟶ Z), Mono (coprod.desc i j) ∧ i ≫ r = 𝟙 X ∧ j ≫ r = 𝟙 X ∧
      stableHomologyEquivalences p I r ∧ stableHomologyEquivalences p I s ∧ Mono s ∧ i ≫ h = f ≫ s ∧ j ≫ h = g ≫ s :=
  ArtinAllFieldsProofs.BrownLocalizationEquality.brown (W := stableHomologyEquivalences p I)
    ⟨fun sq hm hw => ArtinAllFieldsProofs.BrownLocalizationEquality.weakEquiv_of_isPushout p I sq hm hw, fun f => by
      obtain ⟨Z, i, j, r, hm, hi, hj, hr⟩ := exists_cylinder f
      exact ⟨Z, i, j, r, hm, hi, hj, fun a => IsEqv.of_algebra ℤ (ZMod p) (hr a)⟩⟩ f g

theorem spherical_iff {X Y : I ⥤ GSp} (φ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y) :
    Spherical X Y φ ↔ ∃ f, chMap f = φ :=
  ArtinAllFieldsProofs.GammaSpaceWeakPushout.spherical_iff_of (fun f => chMap_map f) (fun φ => exists_roof φ) φ

theorem Spherical.add {X Y : I ⥤ GSp} {φ ψ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y}
    (h : Spherical X Y φ) (h' : Spherical X Y ψ) : Spherical X Y (φ + ψ) :=
  (spherical_iff _).2 (ArtinAllFields.GammaSpaceDiagramSums.exists_chMap_add h h')

instance : (homotopyChains p I).ReflectsIsomorphisms where
  reflects {A B} φ hφ := by
    have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
    let a := (toHo p I).objObjPreimageIso A
    let b := (toHo p I).objObjPreimageIso B
    have h : IsIso (a.hom ≫ φ ≫ b.inv) := by
      obtain ⟨Z, f, s, -, hs, e⟩ := exists_roof (a.hom ≫ φ ≫ b.inv)
      refine ArtinAllFields.GammaSpaceDiagramSums.isIso_of_roof_of_isIso_chMap hs e ?_
      have : IsIso ((homotopyChains p I).map (a.hom ≫ φ ≫ b.inv)) := by
        simp only [Functor.map_comp]; infer_instance
      unfold chMap conjMap
      infer_instance
    have e : φ = a.inv ≫ (a.hom ≫ φ ≫ b.inv) ≫ b.hom := by simp
    rw [e]; infer_instance
instance (J : Type) : PreservesColimitsOfShape (Discrete J) (toHo p I) :=
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  ArtinAllFields.GammaSpaceDiagramSums.preservesCoproducts (toHo p I) (stableHomologyEquivalences p I) (Localization.inverts _ _) J
    (fun f hf => ArtinAllFields.GammaSpaceDiagramSums.stableHomologyEquivalences_sigmaMap f hf)
    (fun φ => let ⟨Z, f, s, _, hs, e⟩ := exists_roof φ; ⟨Z, f, s, hs, e⟩)
    (fun f g h => let ⟨C, Z, i, j, r, s, k, _, hi, hj, hr, hs, _, e₁, e₂⟩ := (toHo_map_eq_iff f g).1 h
      ⟨C, Z, i, j, r, s, k, hi, hj, hr, hs, e₁, e₂⟩)

theorem isZero_toHo_iff (X : I ⥤ GSp) : IsZero ((toHo p I).obj X) ↔ ∀ i, Acyclic (ZMod p) (X.obj i) := by
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  let T : I ⥤ GSp := 𝟙_ (I ⥤ GSp)
  have hT : ∀ i, Acyclic (ZMod p) (T.obj i) := fun i => ArtinAllFields.GammaSpaceDiagramSums.acyclic_unit _
  have to1 : ∀ (Y : HomotopyCategoryOfSpectra p I) (φ ψ : Y ⟶ (toHo p I).obj T), φ = ψ := by
    intro Y φ ψ
    rw [← cancel_epi ((toHo p I).objObjPreimageIso Y).hom]
    have key : ∀ (Y' : I ⥤ GSp) (ω : (toHo p I).obj Y' ⟶ (toHo p I).obj T),
        ω = (toHo p I).map (CartesianMonoidalCategory.toUnit Y') := by
      intro Y' ω
      obtain ⟨Z, f, s, -, hs, e⟩ := exists_roof ω
      have := e =≫ (toHo p I).map (CartesianMonoidalCategory.toUnit Z)
      rwa [Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        CartesianMonoidalCategory.comp_toUnit, CartesianMonoidalCategory.comp_toUnit,
        show CartesianMonoidalCategory.toUnit T = 𝟙 T from CartesianMonoidalCategory.toUnit_unique _ _,
        CategoryTheory.Functor.map_id, Category.comp_id] at this
    rw [key _ (_ ≫ φ), key _ (_ ≫ ψ)]
  have h0 : IsInitial ((toHo p I).obj (⊥_ (I ⥤ GSp))) := IsInitial.isInitialObj _ _ initialIsInitial
  have w0 : stableHomologyEquivalences p I (initial.to T) := ArtinAllFields.GammaSpaceDiagramSums.stableHomologyEquivalences_of_acyclic _
    (fun i => ArtinAllFields.GammaSpaceDiagramSums.acyclic_of_isInitial _ (IsInitial.isInitialObj ((evaluation I GSp).obj i) _ initialIsInitial)) hT
  have := ArtinAllFields.GammaSpaceDiagramSums.isIso_toHo w0
  have hI : IsInitial ((toHo p I).obj T) := h0.ofIso (asIso ((toHo p I).map (initial.to T)))
  have hz : IsZero ((toHo p I).obj T) :=
    ⟨fun Y => ⟨⟨⟨hI.to Y⟩, fun f => hI.hom_ext _ _⟩⟩,
     fun Y => ⟨⟨⟨((toHo p I).objObjPreimageIso Y).inv ≫ (toHo p I).map (CartesianMonoidalCategory.toUnit _)⟩,
      fun f => to1 Y _ _⟩⟩⟩
  constructor
  · intro hX
    have := hX.isIso hz ((toHo p I).map (CartesianMonoidalCategory.toUnit X))
    have hc : IsIso ((chD (ZMod p) I).map (CartesianMonoidalCategory.toUnit X)) := by
      rw [← chMap_map]; unfold chMap conjMap; infer_instance
    exact ArtinAllFields.GammaSpaceDiagramSums.acyclic_of_stableHomologyEquivalences (ArtinAllFields.GammaSpaceDiagramSums.of_isIso_chD hc) hT
  · intro hX
    have := ArtinAllFields.GammaSpaceDiagramSums.isIso_toHo (ArtinAllFields.GammaSpaceDiagramSums.stableHomologyEquivalences_of_acyclic (CartesianMonoidalCategory.toUnit X) hX hT)
    exact hz.of_iso (asIso ((toHo p I).map (CartesianMonoidalCategory.toUnit X)))

theorem nonempty_preadditive : Nonempty (Preadditive (HomotopyCategoryOfSpectra p I)) := by
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  let T : I ⥤ GSp := 𝟙_ (I ⥤ GSp)
  have hz : IsZero ((toHo p I).obj T) := (isZero_toHo_iff T).2 fun i => ArtinAllFields.GammaSpaceDiagramSums.acyclic_unit _
  have : HasZeroObject (HomotopyCategoryOfSpectra p I) := ⟨⟨_, hz⟩⟩
  let : HasZeroMorphisms (HomotopyCategoryOfSpectra p I) := IsZero.hasZeroMorphisms hz
  have : ∀ A B : HomotopyCategoryOfSpectra p I, HasColimit (pair A B) := fun A B => by
    have : HasColimit (pair ((toHo p I).obj ((toHo p I).objPreimage A)) ((toHo p I).obj ((toHo p I).objPreimage B))) :=
      HasColimit.mk ⟨_, mapIsColimitOfPreservesOfIsColimit (toHo p I) _ _ (coprodIsCoprod _ _)⟩
    let e : pair A B ≅ pair ((toHo p I).obj ((toHo p I).objPreimage A)) ((toHo p I).obj ((toHo p I).objPreimage B)) :=
      mapPairIso ((toHo p I).objObjPreimageIso A).symm ((toHo p I).objObjPreimageIso B).symm
    exact hasColimit_of_iso e
  have : HasBinaryCoproducts (HomotopyCategoryOfSpectra p I) := hasBinaryCoproducts_of_hasColimit_pair _
  obtain ⟨δ, N, η, e, hη, nat, dl, dr⟩ := ArtinAllFields.GammaSpaceDiagramSums.exists_delta (p := p) (I := I)
  have hnull : ∀ X, (toHo p I).map (CartesianMonoidalCategory.toUnit X ≫ e X) = 0 := fun X => by
    rw [Functor.map_comp, hz.eq_of_tgt ((toHo p I).map (CartesianMonoidalCategory.toUnit X)) 0, zero_comp]
  have hinv : ∀ (X Y : I ⥤ GSp) (a b : X ⟶ Y),
      inv (coprodComparison (toHo p I) X X) ≫ (coprod.desc ((toHo p I).map a) ((toHo p I).map b)) =
        (toHo p I).map (coprod.desc a b) := fun X Y a b => by
    rw [IsIso.inv_comp_eq]
    rw [coprodComparison, coprod.desc_comp, ← Functor.map_comp, ← Functor.map_comp, coprod.inl_desc, coprod.inr_desc]
  refine ArtinAllFields.GammaSpaceDiagramSums.preadditive_of_roofs (toHo p I) (stableHomologyEquivalences p I) (Localization.inverts _ _)
    (fun φ => let ⟨Z, f, s, _, hs, e⟩ := exists_roof φ; ⟨Z, f, s, hs, e⟩) δ (fun f => nat _ _ f) ?_ ?_ ?_
  · intro X
    have := ArtinAllFields.GammaSpaceDiagramSums.isIso_toHo (hη X)
    rw [← cancel_mono ((toHo p I).map (η X))]
    simp only [Category.assoc, coprod.desc_comp, Category.id_comp, zero_comp]
    rw [← hnull X, hinv, dl]
  · intro X
    have := ArtinAllFields.GammaSpaceDiagramSums.isIso_toHo (hη X)
    rw [← cancel_mono ((toHo p I).map (η X))]
    simp only [Category.assoc, coprod.desc_comp, Category.id_comp, zero_comp]
    rw [← hnull X, hinv, dr]
  · intro X τ h₁ h₂
    obtain ⟨Z, f, s, -, hs, e'⟩ := exists_roof τ
    exact ArtinAllFields.GammaSpaceDiagramSums.isIso_of_roof_of_isIso_chMap hs e'
      (ArtinAllFields.GammaSpaceDiagramSums.isIso_chMap_shear (ArtinAllFields.GammaSpaceDiagramSums.chMap_delta (hη X) (dl X) (dr X)) h₁ h₂)

theorem exists_desc {A B C E : I ⥤ GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f] (s : IsPushout f g u v)
    {Z : HomotopyCategoryOfSpectra p I} (b : (toHo p I).obj B ⟶ Z) (c : (toHo p I).obj C ⟶ Z) (h : (toHo p I).map f ≫ b = (toHo p I).map g ≫ c) :
    ∃ e, (toHo p I).map u ≫ e = b ∧ (toHo p I).map v ≫ e = c :=
  ArtinAllFieldsProofs.GammaSpaceWeakPushout.exists_desc_of (fun f => exists_cylinder f) (fun f g hfg => (toHo_map_eq_iff f g).1 hfg)
    (fun φ => exists_roof φ) s b c h

end ArtinAllFields.GammaSpaceModel
