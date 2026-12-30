import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits DerivedCategory
noncomputable section
namespace EtaleCohomologyTheory
def Univ4i {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {L : C} {K : D} (φ : F.obj L ⟶ K) : Prop :=
  ∀ M : C, Function.Bijective fun b : M ⟶ L => F.map b ≫ φ
section univ
variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {L : C} {K : D}
theorem bijective_map_comp_congr_iso {φ : F.obj L ⟶ K} {M M' : C} (e : M' ≅ M)
    (h : Function.Bijective fun b : M' ⟶ L => F.map b ≫ φ) :
    Function.Bijective fun b : M ⟶ L => F.map b ≫ φ := by
  refine ⟨fun b₁ b₂ hb => ?_, fun y => ?_⟩
  · dsimp only at hb
    have : e.hom ≫ b₁ = e.hom ≫ b₂ := h.1 (by
      dsimp only; simp only [Functor.map_comp, Category.assoc]; rw [hb])
    simpa using this
  · obtain ⟨b, hb⟩ := h.2 (F.map e.hom ≫ y)
    dsimp only at hb ⊢
    refine ⟨e.inv ≫ b, ?_⟩
    simp only [Functor.map_comp, Category.assoc]
    rw [hb, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.id_comp]
theorem universal_comp_iso {φ : F.obj L ⟶ K} (h : Univ4i F φ) {K' : D} (e : K ≅ K') : Univ4i F (φ ≫ e.hom) := by
  intro M
  have := (h M)
  refine ⟨fun b₁ b₂ hb => this.1 ?_, fun y => ?_⟩
  · dsimp only at hb ⊢
    simpa [← Category.assoc] using hb
  · obtain ⟨b, hb⟩ := this.2 (y ≫ e.inv)
    dsimp only at hb ⊢
    refine ⟨b, ?_⟩
    rw [← Category.assoc, hb]; simp
theorem univ_iso_comp4i {L' : C} (e : L' ≅ L) {φ : F.obj L ⟶ K} (h : Univ4i F φ) : Univ4i F (F.map e.hom ≫ φ) := by
  intro M
  refine ⟨fun b₁ b₂ hb => ?_, fun y => ?_⟩
  · dsimp only at hb
    have : b₁ ≫ e.hom = b₂ ≫ e.hom := (h M).1 (by
      dsimp only; simp only [Functor.map_comp, Category.assoc]; exact hb)
    simpa using this
  · obtain ⟨b, hb⟩ := (h M).2 y
    dsimp only at hb ⊢
    refine ⟨b ≫ e.inv, ?_⟩
    rw [← Category.assoc, ← F.map_comp, Category.assoc, e.inv_hom_id, Category.comp_id]; exact hb
theorem univ_of_essSurj4i {C₀ : Type*} [Category* C₀] (Q : C₀ ⥤ C) [Q.EssSurj] {φ : F.obj L ⟶ K}
    (h : ∀ M₀, Function.Bijective fun b : Q.obj M₀ ⟶ L => F.map b ≫ φ) : Univ4i F φ :=
  fun M => bijective_map_comp_congr_iso F (Q.objObjPreimageIso M) (h _)
end univ
section shift
variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
  {L : C} {K : D}
theorem univ_shift4i {φ : F.obj L ⟶ K} (h : Univ4i F φ) (m : ℤ) :
    Univ4i F ((F.commShiftIso m).hom.app L ≫ φ⟦m⟧') := by
  intro M
  refine bijective_map_comp_congr_iso F ((shiftFunctorCompIsoId C (-m) m (by omega)).app M) ?_
  set M' := M⟦-m⟧
  have hs : Function.Bijective fun b' : M' ⟶ L => b'⟦m⟧' :=
    ((shiftEquiv C m).fullyFaithfulFunctor).map_bijective M' L
  rw [← Function.Bijective.of_comp_iff _ hs]
  have e : ((fun b : (M'⟦m⟧ : C) ⟶ L⟦m⟧ => F.map b ≫ (F.commShiftIso m).hom.app L ≫ φ⟦m⟧') ∘
      fun b' : M' ⟶ L => b'⟦m⟧') = (fun y => (F.commShiftIso m).hom.app M' ≫ y) ∘
      (fun z : F.obj M' ⟶ K => z⟦m⟧') ∘ (fun b' : M' ⟶ L => F.map b' ≫ φ) := by
    funext b'
    simp only [Function.comp_apply, Functor.map_comp]
    rw [← Category.assoc, Functor.commShiftIso_hom_naturality, Category.assoc]
  refine e ▸ Function.Bijective.comp ?_ (Function.Bijective.comp ?_ (h M'))
  · exact ⟨fun a b hab => (cancel_epi _).1 hab, fun y => ⟨(F.commShiftIso m).inv.app M' ≫ y, by simp⟩⟩
  · exact ((shiftEquiv D m).fullyFaithfulFunctor).map_bijective _ _
end shift
section cx
variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B] {F : B ⥤ A} {G : A ⥤ B}
  (adj : F ⊣ G) [F.Additive] [G.Additive]
def complexUnitApp₂ {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex B c) :
    K ⟶ (G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K) where
  f i := adj.unit.app (K.X i)
  comm' i j _ := (adj.unit.naturality (K.d i j)).symm
def complexCounitApp₂ {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) :
    (F.mapHomologicalComplex c).obj ((G.mapHomologicalComplex c).obj K) ⟶ K where
  f i := adj.counit.app (K.X i)
  comm' i j _ := (adj.counit.naturality (K.d i j)).symm
def complexAdjunction₂ {ι : Type*} (c : ComplexShape ι) : F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit
  { unit := { app := fun K => complexUnitApp₂ adj K
              naturality := fun K L g => by ext i; exact adj.unit.naturality (g.f i) }
    counit := { app := fun K => complexCounitApp₂ adj K
                naturality := fun K L g => by ext i; exact adj.counit.naturality (g.f i) }
    left_triangle := by
      ext K i; dsimp [complexUnitApp₂, complexCounitApp₂]; erw [Category.id_comp]; exact adj.left_triangle_components (K.X i)
    right_triangle := by
      ext K i; dsimp [complexUnitApp₂, complexCounitApp₂]; erw [Category.id_comp]; exact adj.right_triangle_components (K.X i) }
end cx
section t
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
theorem mapDerivedCategory_isGE₂ (K : DerivedCategory B) (n : ℤ) [K.IsGE n] : (F.mapDerivedCategory.obj K).IsGE n := by
  obtain ⟨K₀, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isGE K n
  have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) n := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro j hj
    exact F.map_isZero (CochainComplex.isZero_of_isStrictlyGE K₀ n j hj)
  have : (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀)).IsGE n := inferInstance
  exact TStructure.t.isGE_of_iso (((F.mapDerivedCategoryFactors.app K₀).symm ≪≫ F.mapDerivedCategory.mapIso e.symm :
    Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) ≅ _)) n
theorem mapDerivedCategory_isLE₂ (K : DerivedCategory B) (n : ℤ) [K.IsLE n] : (F.mapDerivedCategory.obj K).IsLE n := by
  obtain ⟨K₀, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE K n
  have : CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) n := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro j hj
    exact F.map_isZero (CochainComplex.isZero_of_isStrictlyLE K₀ n j hj)
  have : (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀)).IsLE n := inferInstance
  exact TStructure.t.isLE_of_iso (((F.mapDerivedCategoryFactors.app K₀).symm ≪≫ F.mapDerivedCategory.mapIso e.symm :
    Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) ≅ _)) n
end t
section dadj
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
def dAdj4i : F.mapDerivedCategory ⊣ G.mapDerivedCategory :=
  letI : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  (complexAdjunction₂ adj (ComplexShape.up ℤ)).localization Q (HomologicalComplex.quasiIso B _) Q
    (HomologicalComplex.quasiIso A _) _ _
theorem dAdj4i_counit_app (X : CochainComplex A ℤ) :
    (dAdj4i adj).counit.app (Q.obj X) = F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app X) ≫
      F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex _).obj X) ≫
        Q.map ((complexAdjunction₂ adj (ComplexShape.up ℤ)).counit.app X) := by
  let : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact Adjunction.localization_counit_app (complexAdjunction₂ adj (ComplexShape.up ℤ)) Q (HomologicalComplex.quasiIso B _) Q
    (HomologicalComplex.quasiIso A _) _ _ X
theorem univ_dAdj4i_counit (Y : DerivedCategory A) : Univ4i F.mapDerivedCategory ((dAdj4i adj).counit.app Y) := by
  intro M
  have e : (fun b : M ⟶ G.mapDerivedCategory.obj Y => F.mapDerivedCategory.map b ≫ (dAdj4i adj).counit.app Y) =
      ((dAdj4i adj).homEquiv M Y).symm := by
    funext b; rw [Adjunction.homEquiv_counit]
  rw [e]; exact Equiv.bijective _
def dAdjEquiv4i (X : DerivedCategory B) (Y : DerivedCategory A) (n : ℤ) :
    ShiftedHom (F.mapDerivedCategory.obj X) Y n ≃ ShiftedHom X (G.mapDerivedCategory.obj Y) n :=
  (Equiv.ofBijective (fun a : ShiftedHom X (G.mapDerivedCategory.obj Y) n =>
    (a.map F.mapDerivedCategory).comp (ShiftedHom.mk₀ 0 rfl ((dAdj4i adj).counit.app Y)) (zero_add n)) (by
      have := univ_shift4i _ (univ_dAdj4i_counit adj Y) n X
      convert this using 1
      funext a
      rw [ShiftedHom.comp_mk₀, ShiftedHom.map, Category.assoc])).symm
theorem dAdjEquiv4i_symm_apply (X : DerivedCategory B) (Y : DerivedCategory A) (n : ℤ)
    (a : ShiftedHom X (G.mapDerivedCategory.obj Y) n) :
    (dAdjEquiv4i adj X Y n).symm a =
      (a.map F.mapDerivedCategory).comp (ShiftedHom.mk₀ 0 rfl ((dAdj4i adj).counit.app Y)) (zero_add n) := rfl
end dadj

section hm
open AlgebraicGeometry
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y}
theorem bijective_ofD (K L : D Λ X) (n : ℤ) : Function.Bijective (ofD : ShiftedHom L K n → DerivedArrowOver (𝟙 X) n K L) :=
  (ofDEquiv K L n).bijective
theorem isPush_iff_univ4i (φ : DerivedArrowOver f n K L) : φ.IsPush ↔ Univ4i (derivedEtalePullback Λ f) φ.hom := by
  constructor
  · intro h M
    have hb := h 0 n (add_zero n) M
    have e : (fun b : M ⟶ L => (derivedEtalePullback Λ f).map b ≫ φ.hom) =
        (fun ψ : DerivedArrowOver (𝟙 Y) 0 L M => φ.comp ψ f n) ∘ (fun b : M ⟶ L => ofD (ShiftedHom.mk₀ 0 rfl b)) := by
      funext b
      simp only [Function.comp_apply]
      have := comp_ofD_hom φ (ShiftedHom.mk₀ 0 rfl b) (add_zero n)
      rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] at this
      exact this.symm
    rw [e]
    exact hb.comp ((bijective_ofD L M 0).comp (ShiftedHom.homEquiv 0 rfl).bijective)
  · intro h m k hk M
    have hu := universal_comp_iso _ (univ_shift4i _ h m) ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K) M
    rw [← Function.Bijective.of_comp_iff _ (bijective_ofD L M m)]
    have e2 : ((fun ψ : DerivedArrowOver (𝟙 Y) m L M => φ.comp ψ f k) ∘ ofD) = (fun b : ShiftedHom M L m =>
        (derivedEtalePullback Λ f).map b ≫ (((derivedEtalePullback Λ f).commShiftIso m).hom.app L ≫ φ.hom⟦m⟧') ≫
          ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K).hom) := by
      funext b
      simp only [Function.comp_apply]
      refine (comp_ofD_hom φ b hk).trans ?_
      simp only [ShiftedHom.comp, ShiftedHom.map, Category.assoc, Iso.app_hom, Iso.symm_hom]
    rw [e2]; exact hu

end DerivedArrowOver
theorem exists_push_of_exact4i (f : X ⟶ Y) [PreservesFiniteColimits (push Λ f)] (K : D Λ X) :
    ∃ (L : D Λ Y) (φ : DerivedArrowOver f 0 K L), φ.IsPush ∧ (∀ a, K.IsGE a → L.IsGE a) ∧ ∀ b, K.IsLE b → L.IsLE b := by
  refine ⟨(push Λ f).mapDerivedCategory.obj K, DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl ((dAdj4i (etalePullbackPushAdj Λ f)).counit.app K)),
    ?_, fun a ha => mapDerivedCategory_isGE₂ _ K a, fun b hb => mapDerivedCategory_isLE₂ _ K b⟩
  rw [DerivedArrowOver.isPush_iff_univ4i]
  exact universal_comp_iso _ (univ_dAdj4i_counit (etalePullbackPushAdj Λ f) K) ((shiftFunctorZero' (D Λ X) (0 : ℤ) rfl).symm.app _)
end hm
end EtaleCohomologyTheory
