import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Defs
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Prods

theorem exists_cone {J C T E : Type*} [Category* J] [Category* C] [Category* T] [Category* E] (F : C ⥤ T) [F.Full] [F.Faithful]
    (G : T ⥤ E) [HasLimitsOfShape J C] [PreservesLimitsOfShape J (F ⋙ G)] (K : J ⥤ T) (h : ∀ j, F.essImage (K.obj j)) :
    ∃ c : Cone K, F.essImage c.pt ∧ Nonempty (IsLimit (G.mapCone c)) ∧
      ∀ s : Cone K, F.essImage s.pt → ∃! u : s.pt ⟶ c.pt, ∀ j, u ≫ c.π.app j = s.π.app j := by
  let e := F.toEssImage.asEquivalence
  have : HasLimitsOfShape J F.essImage.FullSubcategory := Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  have : PreservesLimitsOfShape J (F.essImage.ι ⋙ G) :=
    preservesLimitsOfShape_of_natIso (F := e.inverse ⋙ F ⋙ G) (e.invFunIdAssoc (F.essImage.ι ⋙ G))
  have hc := limit.isLimit (F.essImage.lift K h)
  generalize limit.cone (F.essImage.lift K h) = c at hc
  refine ⟨F.essImage.ι.mapCone c, c.pt.2, ⟨isLimitOfPreserves (F.essImage.ι ⋙ G) hc⟩, fun s hs => ?_⟩
  obtain ⟨u, fac, uniq⟩ := hc.existsUnique
    ⟨⟨s.pt, hs⟩, fun j => ObjectProperty.homMk (s.π.app j), fun _ _ f => ObjectProperty.hom_ext _ (s.π.naturality f)⟩
  exact ⟨u.hom, fun j => congrArg (·.hom) (fac j), fun v hv =>
    congrArg (·.hom) (uniq (ObjectProperty.homMk v) fun j => ObjectProperty.hom_ext _ (hv j))⟩

variable {p : ℕ} {I J : Type} [SmallCategory I] (S : Stab p I)

theorem essImage_iff (m : ℤ) (A : S.T) : (S.ι ⋙ shiftFunctor S.T (-m)).essImage A ↔ (S.ch.obj A).IsLE m := by
  have sh {B : S.T} {a : ℤ} (b c : ℤ) (_ : (S.ch.obj B).IsLE a) (e : b + c = a) : (S.ch.obj (B⟦b⟧)).IsLE c :=
    have := DerivedCategory.TStructure.t.isLE_shift (S.ch.obj B) a b c e
    DerivedCategory.TStructure.t.isLE_of_iso (X := (S.ch.obj B)⟦b⟧) ((S.ch.commShiftIso b).app B).symm c
  refine ⟨fun ⟨X, ⟨e⟩⟩ => ?_, fun h => ?_⟩
  · have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
    have := sh (-m) m ((S.connective (S.ι.obj X)).2 ⟨_, ⟨S.ι.mapIso ((toHo p I).objObjPreimageIso X)⟩⟩) (by simp)
    exact DerivedCategory.TStructure.t.isLE_of_iso (X := S.ch.obj ((S.ι.obj X)⟦-m⟧)) (S.ch.mapIso e) m
  · obtain ⟨X, ⟨e⟩⟩ := (S.connective _).1 (sh m 0 h (by simp))
    exact ⟨(toHo p I).obj X, ⟨(shiftFunctor S.T (-m)).mapIso e ≪≫ shiftShiftNeg A m⟩⟩

theorem family (_ : HasProductsOfShape J (HomotopyCategoryOfSpectra p I)) (_ : PreservesLimitsOfShape (Discrete J) (homotopyChains p I)) (A : J → S.T) (n : ℤ)
    (h : ∀ j, (S.ch.obj (A j)).IsLE n) : HasProduct A ∧ PreservesLimit (Discrete.functor A) S.ch := by
  have (m : ℤ) : PreservesLimitsOfShape (Discrete J) ((S.ι ⋙ shiftFunctor S.T m) ⋙ S.ch) :=
    preservesLimitsOfShape_of_natIso (Functor.associator _ _ _ ≪≫ S.ι.isoWhiskerLeft (S.ch.commShiftIso m) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S.chIso _).symm
  have mem {B : S.T} {a m : ℤ} (_ : (S.ch.obj B).IsLE a) (le : a ≤ m) :=
    (essImage_iff S m B).2 (DerivedCategory.TStructure.t.isLE_of_le _ a m le)
  have key {m : ℤ} (le : n ≤ m) := exists_cone (S.ι ⋙ shiftFunctor S.T (-m)) S.ch (Discrete.functor A) fun j => mem (h j.as) le
  obtain ⟨c, mc, ⟨hc⟩, -⟩ := key le_rfl
  suffices l : IsLimit c from ⟨⟨c, l⟩, preservesLimit_of_preserves_limit_cone l hc⟩
  refine .ofExistsUnique fun s => ?_
  obtain ⟨a, ha⟩ := S.bounded s.pt
  obtain ⟨d, -, ⟨hd⟩, univ⟩ := key (le_max_left n a)
  obtain ⟨u, hu, -⟩ := univ c (mem ((essImage_iff S n _).1 mc) le_sup_left)
  have : IsIso u := by
    let v : S.ch.mapCone c ⟶ S.ch.mapCone d := (Cone.functoriality _ S.ch).map ⟨u, hu⟩
    have := hc.hom_isIso hd v
    exact (isIso_iff_of_reflects_iso u S.ch).1 ((Cone.forget _).map_isIso v)
  refine ((asIso u).homToEquiv.existsUnique_congr fun v => forall_congr' fun j => ?_).2 (univ s (mem ha le_sup_right))
  exact Eq.congr_left ((Category.assoc v u _).trans (congrArg (v ≫ ·) (hu j))).symm

end ArtinAllFields.GammaSpaceModel.Prods
