import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopySums.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory CartesianMonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceDiagramSums
open ArtinAllFields.GammaSpaceModel

variable {p : ℕ} {I : Type} [SmallCategory I]

scoped instance (R : Type) [CommRing R] : (pack R I (ComplexShape.down ℕ)).Additive where
  map_add := by intros; rfl

scoped instance (R : Type) [CommRing R] : (each I (alternatingFaceMapComplex (ModuleCat.{0} R))).Additive where
  map_add {X Y f g} := by
    ext i : 2
    exact (alternatingFaceMapComplex (ModuleCat.{0} R)).map_add

scoped instance (R : Type) [CommRing R] : (complexToDerived R I).Additive := by unfold complexToDerived; infer_instance
scoped instance (R : Type) [CommRing R] : (toD R I).Additive := by unfold toD; infer_instance

theorem preservesCoproducts_derivedChains (R : Type) [CommRing R] (J : Type) [Finite J] :
    PreservesColimitsOfShape (Discrete J) (chD R I) := by
  have : PreservesFiniteCoproducts (toD R I) := inferInstance
  unfold chD
  infer_instance

theorem isZero_derivedChains_unit : IsZero ((chD (ZMod p) I).obj (𝟙_ (I ⥤ GSp))) := by
  have h := preservesCoproducts_derivedChains (I := I) (ZMod p) PEmpty.{1}
  have hb := (IsInitial.isInitialObj (chD (ZMod p) I) _ (initialIsInitial (C := I ⥤ GSp))).isZero
  have hw : stableHomologyEquivalences p I (initial.to (𝟙_ (I ⥤ GSp))) := stableHomologyEquivalences_of_acyclic _
    (fun i => acyclic_of_isInitial _ (IsInitial.isInitialObj ((evaluation I GSp).obj i) _ initialIsInitial))
    (fun i => acyclic_unit _)
  have : IsIso ((chD (ZMod p) I).map (initial.to (𝟙_ (I ⥤ GSp)))) := (isIso_complexToDerived_iff _ _ _).2 hw
  exact hb.of_iso (asIso ((chD (ZMod p) I).map (initial.to (𝟙_ (I ⥤ GSp))))).symm

theorem isIso_derivedChains_map {X Y : I ⥤ GSp} {f : X ⟶ Y} (h : stableHomologyEquivalences p I f) : IsIso ((chD (ZMod p) I).map f) :=
  (isIso_complexToDerived_iff _ _ _).2 h

theorem of_isIso_chD {X Y : I ⥤ GSp} {f : X ⟶ Y} (h : IsIso ((chD (ZMod p) I).map f)) : stableHomologyEquivalences p I f :=
  (isIso_complexToDerived_iff _ _ _).1 h

theorem chMap_comp {X Y Z : I ⥤ GSp} (f : (toHo p I).obj X ⟶ (toHo p I).obj Y) (g : (toHo p I).obj Y ⟶ (toHo p I).obj Z) :
    chMap (f ≫ g) = chMap f ≫ chMap g := by
  simp [chMap, conjMap]

theorem chMap_Q {X Y : I ⥤ GSp} (f : X ⟶ Y) : chMap ((toHo p I).map f) = (chD _ I).map f := by
  unfold chMap conjMap
  have := (homotopyChainsFac p I).hom.naturality f
  rw [Functor.comp_map] at this
  rw [this, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

theorem chMap_cancel {X Y Z : I ⥤ GSp} {φ : (toHo p I).obj X ⟶ (toHo p I).obj Y} {s : Y ⟶ Z} {f : X ⟶ Z}
    (h : φ ≫ (toHo p I).map s = (toHo p I).map f) : chMap φ ≫ (chD _ I).map s = (chD _ I).map f := by
  rw [← chMap_Q, ← chMap_comp, h, chMap_Q]

theorem isIso_toHo {X Y : I ⥤ GSp} {f : X ⟶ Y} (h : stableHomologyEquivalences p I f) : IsIso ((toHo p I).map f) :=
  Localization.inverts (toHo p I) (stableHomologyEquivalences p I) f h

theorem exists_delta : ∃ (δ : ∀ X : I ⥤ GSp, (toHo p I).obj X ⟶ (toHo p I).obj (X ⨿ X))
    (N : (I ⥤ GSp) → (I ⥤ GSp)) (η : ∀ X, X ⟶ N X) (e : ∀ X, 𝟙_ (I ⥤ GSp) ⟶ N X),
    (∀ X, stableHomologyEquivalences p I (η X)) ∧
    (∀ (X Y) (f : X ⟶ Y), (toHo p I).map f ≫ δ Y = δ X ≫ (toHo p I).map (coprod.map f f)) ∧
    (∀ X, δ X ≫ (toHo p I).map (coprod.desc (η X) (toUnit X ≫ e X)) = (toHo p I).map (η X)) ∧
    (∀ X, δ X ≫ (toHo p I).map (coprod.desc (toUnit X ≫ e X) (η X)) = (toHo p I).map (η X)) := by
  obtain ⟨F, η, e, he, hred, hη⟩ := exists_reduced
  let N : (I ⥤ GSp) → (I ⥤ GSp) := fun X => X ⋙ F
  let H : ∀ X, X ⟶ N X := fun X => Functor.whiskerLeft X η
  let E : ∀ X, 𝟙_ (I ⥤ GSp) ⟶ N X := fun X =>
    { app i := e (X.obj i)
      naturality i j u := point_unique (hred _) _ _ }
  have hE : ∀ (X Y : I ⥤ GSp) (f : X ⟶ Y), E X ≫ Functor.whiskerRight f F = E Y := fun X Y f =>
    NatTrans.ext (funext fun i => point_unique (hred _) _ _)
  have hH : ∀ X, stableHomologyEquivalences p I (H X) := fun X i => hη _ _
  let w : ∀ X, X ⨿ X ⟶ N X ⊗ N X := fun X =>
    coprod.desc (lift (H X) (toUnit X ≫ E X)) (lift (toUnit X ≫ E X) (H X))
  let d : ∀ X, X ⟶ N X ⊗ N X := fun X => lift (H X) (H X)
  have hw : ∀ X, stableHomologyEquivalences p I (w X) := fun X => by
    have h1 : w X = coprod.map (H X) (H X) ≫
        coprod.desc (lift (𝟙 (N X)) (toUnit _ ≫ E X)) (lift (toUnit _ ≫ E X) (𝟙 (N X))) := by
      simp [w]
    rw [h1]
    refine stableHomologyEquivalences_comp (stableHomologyEquivalences_coprodMap (hH X) (hH X)) fun i => ?_
    have h2 := isEqv_sum_prod (ZMod p) (hred (X.obj i)) (hred (X.obj i)) (e _) (e _)
    let c : (N X).obj i ⨿ (N X).obj i ≅ (N X ⨿ N X).obj i :=
      PreservesColimitPair.iso ((evaluation I GSp).obj i) (N X) (N X)
    have h3 : c.hom ≫ (coprod.desc (lift (𝟙 (N X)) (toUnit _ ≫ E X)) (lift (toUnit _ ≫ E X) (𝟙 (N X)))).app i =
        coprod.desc (lift (𝟙 (F.obj (X.obj i))) (toUnit _ ≫ e _)) (lift (toUnit _ ≫ e _) (𝟙 (F.obj (X.obj i)))) := by
      apply coprod.hom_ext
      · erw [coprod.inl_desc]
        simp only [c, PreservesColimitPair.iso_hom, coprodComparison, coprod.inl_desc_assoc, evaluation_obj_map]
        erw [← NatTrans.comp_app, coprod.inl_desc]
        rfl
      · erw [coprod.inr_desc]
        simp only [c, PreservesColimitPair.iso_hom, coprodComparison, coprod.inr_desc_assoc, evaluation_obj_map]
        erw [← NatTrans.comp_app, coprod.inr_desc]
        rfl
    rw [isEqv_iff] at h2 ⊢
    intro n
    have := h2 n
    rw [← h3] at this
    erw [Functor.map_comp] at this
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((ArtinAllFields.GammaSpaceModel.H (ZMod p) n).map c.hom) _ inferInstance this
  have hi := fun X => isIso_toHo (hw X)
  let δ : ∀ X, (toHo p I).obj X ⟶ (toHo p I).obj (X ⨿ X) := fun X =>
    (toHo p I).map (d X) ≫ inv ((toHo p I).map (w X))
  refine ⟨δ, N, H, E, hH, fun X Y f => ?_, fun X => ?_, fun X => ?_⟩
  · have hn : H X ≫ Functor.whiskerRight f F = f ≫ H Y :=
      NatTrans.ext (funext fun i => (η.naturality (f.app i)).symm)
    have hd : d X ≫ (Functor.whiskerRight f F ⊗ₘ Functor.whiskerRight f F) = f ≫ d Y := by
      simp [d, hn, comp_lift]
    have hwn : w X ≫ (Functor.whiskerRight f F ⊗ₘ Functor.whiskerRight f F) = coprod.map f f ≫ w Y := by
      apply coprod.hom_ext <;> simp [w, hn, hE, comp_lift, comp_toUnit_assoc]
    simp only [δ]
    rw [← cancel_mono ((toHo p I).map (w Y))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Functor.map_comp]
    rw [← hwn, ← hd]
    simp
  · have h : w X ≫ fst _ _ = coprod.desc (H X) (toUnit X ≫ E X) := by apply coprod.hom_ext <;> simp [w]
    simp only [δ]
    rw [← h, Category.assoc, Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp]
    simp [d]
  · have h : w X ≫ snd _ _ = coprod.desc (toUnit X ≫ E X) (H X) := by apply coprod.hom_ext <;> simp [w]
    simp only [δ]
    rw [← h, Category.assoc, Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp]
    simp [d]

end ArtinAllFields.GammaSpaceDiagramSums
