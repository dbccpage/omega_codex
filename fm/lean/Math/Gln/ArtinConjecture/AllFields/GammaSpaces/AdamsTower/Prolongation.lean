import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Devissage
import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Pretriangulated Triangulated HomologicalComplex AlgebraicTopology Simplicial Opposite
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

lemma shortExact_extend {A : Type*} [Category* A] [Abelian A] {ι ι' : Type} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') {S : ShortComplex (HomologicalComplex A c)} (h : ∀ i, (S.map (eval _ _ i)).ShortExact) :
    (S.map (e.extendFunctor A)).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun j => ?_
  by_cases! hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    let u : e.extendFunctor A ⋙ eval _ _ j ≅ eval _ _ i :=
      NatIso.ofComponents (fun K => K.extendXIso e hi) fun f => by simp [extendMap_f f e hi]
    exact ShortComplex.shortExact_of_iso (S.mapNatIso u.symm) (h i)
  · exact .mk' (ShortComplex.exact_of_isZero_X₂ _ (isZero_extend_X _ e j hj)) ((isZero_extend_X _ e j hj).mono _)
      ((isZero_extend_X _ e j hj).epi _)

lemma exists_extend_iso {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℤ) [K.IsStrictlyLE 0] :
    ∃ L : ChainComplex A ℕ, Nonempty (L.extend ComplexShape.embeddingDownNat ≅ K) := by
  have : K.IsStrictlySupported ComplexShape.embeddingDownNat :=
    ⟨fun i hi => K.isZero_of_isStrictlyLE 0 i (by have : -((-i).toNat : ℤ) ≠ i := hi _; omega)⟩
  exact ⟨_, ⟨(HomologicalComplex.truncLEIso K _).symm ≪≫ asIso (HomologicalComplex.ιTruncLE K ComplexShape.embeddingDownNat)⟩⟩

section
variable {C A : Type*} [Category* C] [Category* A] [Abelian A]

def altFlip (F : SimplicialObject (C ⥤ A)) : ((alternatingFaceMapComplex _).obj F).asFunctor ≅ F.flip ⋙ alternatingFaceMapComplex A :=
  NatIso.ofComponents (fun V => Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro _ n rfl
    simp [alternatingFaceMapComplex_obj_d, NatTrans.app_sum, SimplicialObject.δ]))
    fun f => HomologicalComplex.hom_ext _ _ fun n => (Category.comp_id _).trans (Category.id_comp _).symm

lemma quasiIso_flip {F G : SimplicialObject (C ⥤ A)} (f : F ⟶ G) (h : QuasiIso ((alternatingFaceMapComplex _).map f)) (V : C) :
    QuasiIso ((alternatingFaceMapComplex A).map (((CategoryTheory.flipFunctor _ _ _).map f).app V)) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk ((altFlip F).app V) ((altFlip G).app V)
    (HomologicalComplex.hom_ext _ _ fun _ => (Category.id_comp _).trans (Category.comp_id _).symm))).1
      ((quasiIso_iff_evaluation _).1 h V)

def homologyAsFunctor (K : ChainComplex (C ⥤ A) ℕ) (i : ℕ) : K.asFunctor ⋙ homologyFunctor _ _ i ≅ K.homology i :=
  NatIso.ofComponents (fun V => (K.sc i).mapHomologyIso ((evaluation _ _).obj V)) fun f =>
    ((Iso.eq_inv_comp _).1 (NatTrans.app_homology ((evaluation C A).map f) (K.sc i))).symm
end

variable {R : Type} [CommRing R] {I : Type} [SmallCategory I]

lemma mono_of_epi_id (e : 𝟭 (ModuleCat.{0} R) ⟶ 𝟭 _) (h : Epi e) : Mono e := by
  obtain ⟨r, hr⟩ : ∃ r : R, e.app (.of R R) r = (1 : R) := (ModuleCat.epi_iff_surjective (e.app (.of R R))).1 inferInstance (1 : R)
  have (V : ModuleCat.{0} R) : Mono (e.app V) := mono_of_mono_fac (f := r • 𝟙 V) (h := 𝟙 V) <| by
    ext (v : V)
    have : e.app V (r • v) = (show R from e.app (.of R R) r) • v :=
      ConcreteCategory.congr_hom (e.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton R V v))) r
    rw [hr, map_smul] at this
    exact this.trans (one_smul _ _)
  exact NatTrans.mono_of_mono_app e

instance isLE_complexToDerived (X : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ) : ((complexToDerived R I).obj X).IsLE 0 :=
  inferInstanceAs ((DerivedCategory.Q.obj (((pack R I _).obj X).extend ComplexShape.embeddingDownNat)).IsLE 0)

lemma exists_toDerived_obj_iso (M : D R I) [M.IsLE 0] : ∃ N, Nonempty ((toD R I).obj N ≅ M) := by
  obtain ⟨K, _, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isLE 0
  obtain ⟨L, ⟨e'⟩⟩ := exists_extend_iso K
  obtain ⟨E, j, hj⟩ : ∃ (E : SimplicialObject (ModuleCat.{0} R) ≌ ChainComplex _ ℕ) (j : E.functor ⟶ alternatingFaceMapComplex _),
      ∀ X, QuasiIso (j.app X) := ⟨Abelian.DoldKan.equivalence, inclusionOfMooreComplex _, fun X =>
      (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).quasiIso_hom⟩
  have := (isIso_complexToDerived_iff R I (Functor.whiskerLeft (L.asFunctor ⋙ E.inverse) j)).2 fun _ => hj _
  have u : (complexToDerived R I).obj L.asFunctor ≅ M := DerivedCategory.Q.mapIso e' ≪≫ e.symm
  exact ⟨L.asFunctor ⋙ E.inverse, ⟨(@asIso _ _ _ _ _ this).symm ≪≫ (complexToDerived R I).mapIso (Functor.isoWhiskerLeft L.asFunctor E.counitIso) ≪≫ u⟩⟩

variable (N : I ⥤ SimplicialObject (ModuleCat.{0} R))

def simplicialProlongation : SimplicialObject (ModuleCat.{0} R ⥤ ModuleCat.{0} R) ⥤ I ⥤ SimplicialObject (ModuleCat.{0} R) :=
  CategoryTheory.flipFunctor _ _ _ ⋙ Functor.whiskeringRight SimplexCategoryᵒᵖ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (diagonal _) ⋙
    (Functor.whiskeringLeft _ _ _).obj N

def prolongationComplex := simplicialProlongation N ⋙ each I (alternatingFaceMapComplex _) ⋙ pack R I _
instance : (prolongationComplex N).Additive := ⟨rfl⟩
instance : (simplicialProlongation N ⋙ toD R I).Additive :=
  inferInstanceAs (prolongationComplex N ⋙ ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q).Additive

lemma isExact_prolongation_comp_toD : IsExact (simplicialProlongation N ⋙ toD R I) where
  le _ := isLE_complexToDerived _
  tri {S} h := by
    have := shortExact_extend ComplexShape.embeddingDownNat (S := S.map (prolongationComplex N)) fun n =>
      (h.map_of_exact ((evaluation _ _).obj (op ⦋n⦌))).map_of_exact ((Functor.whiskeringLeft _ _ _).obj (N.flip.obj (op ⦋n⦌)))
    exact ⟨_, DerivedCategory.triangleOfSES_distinguished this⟩

end ArtinAllFields.GammaSpaceModel.AdamsTower
