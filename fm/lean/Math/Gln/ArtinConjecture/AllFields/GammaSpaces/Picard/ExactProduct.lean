import Gln.ArtinConjecture.AllFields.GammaSpaces.DayConvolution.HomotopyCategory
import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.Telescope
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Existence
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic

section
variable {B C E : Type*} [Category* B] [Category* C] [Category* E] (L : B ⥤ C) [L.EssSurj] {J : Type}

def preIso (K : Discrete J ⥤ C) : (Discrete.functor fun j => L.objPreimage (K.obj ⟨j⟩)) ⋙ L ≅ K := Discrete.natIso fun _ => L.objObjPreimageIso _

theorem has_sums [HasColimitsOfShape (Discrete J) B] [PreservesColimitsOfShape (Discrete J) L] : HasColimitsOfShape (Discrete J) C :=
  ⟨fun K => hasColimit_of_iso (preIso L K).symm⟩

theorem preserves_sums [HasColimitsOfShape (Discrete J) B] [PreservesColimitsOfShape (Discrete J) L] {F : C ⥤ E} {G : B ⥤ E} (e : G ≅ L ⋙ F)
    [PreservesColimitsOfShape (Discrete J) G] : PreservesColimitsOfShape (Discrete J) F :=
  have := preservesColimitsOfShape_of_natIso (J := Discrete J) e
  have (K : Discrete J ⥤ B) : PreservesColimit (K ⋙ L) F := preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves L (colimit.isColimit K)) (isColimitOfPreserves (L ⋙ F) (colimit.isColimit K))
  ⟨fun {K} => preservesColimit_of_iso_diagram F (preIso L K)⟩

variable [Preadditive C]

theorem additive_of_sums [Preadditive E] (F : C ⥤ E) (_ : HasBinaryCoproducts C) (_ : PreservesColimitsOfShape (Discrete WalkingPair) F)
    (_ : HasInitial C) (_ : PreservesColimitsOfShape (Discrete PEmpty.{1}) F) [HasZeroObject E] : F.Additive :=
  have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := C)
  have := hasZeroObject_of_hasInitial_object (C := C)
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  F.additive_of_preservesBinaryBiproducts

theorem Cof.of_iso {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : Cof f g) (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') :
    Cof (a.inv ≫ f ≫ b.hom) (b.inv ≫ g ≫ c.hom) where
  zero := by simp [reassoc_of% h.zero]
  desc k e := let ⟨l, e⟩ := h.desc (b.hom ≫ k) (by simpa using e); ⟨c.inv ≫ l, by simp [e]⟩
  epi r e := have := h.epi (b.hom ≫ r ≫ a.inv) (by simpa using a.hom ≫= e =≫ a.inv); inferInstance

open Pretriangulated in
theorem Cof.of_triangle [Preadditive E] [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] (F : C ⥤ E)
    [F.Full] [F.Faithful] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {δ} (h : Triangle.mk (F.map f) (F.map g) δ ∈ distTriang E) : Cof f g where
  zero := F.map_injective (by rw [F.map_comp, F.map_zero]; exact comp_distTriang_mor_zero₁₂ _ h)
  desc k e := by
    obtain ⟨l, e⟩ := Triangle.yoneda_exact₂ _ h (F.map k) (show F.map f ≫ F.map k = 0 by rw [← F.map_comp, e, F.map_zero])
    obtain ⟨l, rfl⟩ := F.map_surjective l
    exact ⟨l, F.map_injective ((F.map_comp ..).trans e.symm)⟩
  epi r e := have : IsSplitMono f := ⟨⟨r, e⟩⟩
    F.epi_of_epi_map (Triangle.epi₂ _ h (Triangle.mor₃_eq_zero_of_mono₁ _ h (inferInstance : Mono (F.map f))))
end

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

theorem exists_model {X Y : HomotopyCategoryOfSpectra p I} (φ : X ⟶ Y) : ∃ (A B : I ⥤ GSp) (f : A ⟶ B) (a : (toHo p I).obj A ≅ X) (b : (toHo p I).obj B ≅ Y),
    Mono f ∧ a.inv ≫ (toHo p I).map f ≫ b.hom = φ := by
  obtain ⟨A, ⟨a⟩⟩ := (Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)).1 X
  obtain ⟨B, ⟨b⟩⟩ := (Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)).1 Y
  obtain ⟨Z, f, s, m, w, e⟩ := exists_roof (a.hom ≫ φ ≫ b.inv)
  have := Localization.inverts (toHo p I) (stableHomologyEquivalences p I) s w
  exact ⟨A, Z, f, a, (asIso ((toHo p I).map s)).symm ≪≫ b, by rw [← coprod.inl_desc f s]; infer_instance, by simp [← e]⟩

variable [Preadditive (HomotopyCategoryOfSpectra p I)]

theorem additive_of {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E] {F : HomotopyCategoryOfSpectra p I ⥤ E} {G} (e : G ≅ toHo p I ⋙ F)
    (_ : ∀ (J : Type) [Finite J], PreservesColimitsOfShape (Discrete J) G) : F.Additive :=
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  additive_of_sums F (has_sums (toHo p I)) (preserves_sums _ e) (has_sums (toHo p I)) (preserves_sums _ e)

omit [Preadditive (HomotopyCategoryOfSpectra p I)] in
theorem isZero_pt : IsZero ((toHo p I).obj (𝟙_ _)) := (isZero_toHo_iff _).2 fun _ => acyclic_cst _ (𝟙_ _)

variable (p I) [MonoidalCategory (HomotopyCategoryOfSpectra p I)] [BraidedCategory (HomotopyCategoryOfSpectra p I)] [(FlatGammaDiagram.ho p I).Monoidal]

theorem monoidalPreadditive : MonoidalPreadditive (HomotopyCategoryOfSpectra p I) := by
  have := (isZero_pt (p := p) (I := I)).hasZeroObject
  have r (X : HomotopyCategoryOfSpectra p I) : (tensorRight X).Additive := let ⟨_, _, _, ⟨e⟩⟩ := FlatGammaDiagram.exists_strict X; additive_of e fun _ _ => inferInstance
  have l (X : HomotopyCategoryOfSpectra p I) : (tensorLeft X).Additive := Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X).symm
  exact ⟨(tensorLeft _).map_zero _ _, (tensorRight _).map_zero _ _, fun _ _ => (tensorLeft _).map_add, fun _ _ => (tensorRight _).map_add⟩

theorem exact_ho : Exact (HomotopyCategoryOfSpectra p I) := by
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  have := has_sums (J := ℕ) (toHo p I)
  have := monoidalPreadditive p I
  refine ⟨fun X => let ⟨_, _, _, ⟨e⟩⟩ := FlatGammaDiagram.exists_strict X; preserves_sums _ e, fun φ => ?_⟩
  obtain ⟨A, B, f, a, b, _, rfl⟩ := exists_model φ
  obtain ⟨E, u, v, s⟩ : ∃ (E : I ⥤ GSp) (u : B ⟶ E) (v : _), IsPushout f (CartesianMonoidalCategory.toUnit A) u v := ⟨_, _, _, .of_hasPushout ..⟩
  refine ⟨_, b.inv ≫ (toHo p I).map u, fun {X Φ} i => ?_⟩
  obtain ⟨Ψ, _, _, ⟨e⟩⟩ := FlatGammaDiagram.exists_strict X
  obtain ⟨S⟩ := nonempty_stab p I
  obtain ⟨δ, h⟩ := S.triangle (s.map Ψ) ((isZero_toHo_iff _).1 (((tensorRight X).map_isZero isZero_pt).of_iso (e.app _)))
  replace e := e ≪≫ Functor.isoWhiskerLeft _ i
  have c : Cof ((Ψ ⋙ toHo p I).map f) ((Ψ ⋙ toHo p I).map u) := .of_triangle S.ι h
  replace c := c.of_iso (e.app _) (e.app _) (e.app _)
  simp only [Iso.app_inv, Iso.app_hom, NatIso.naturality_1] at c
  replace c : Cof (Φ.map ((toHo p I).map f)) (Φ.map ((toHo p I).map u)) := c
  simpa using c.of_iso (Φ.mapIso a) (Φ.mapIso b) (.refl _)

end ArtinAllFields.GammaSpaceModel.Pic
