import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.ForMathlib.Compatibility.ShortNames
section
open CategoryTheory Limits
noncomputable section
namespace EtaleCohomologyTheory
section HC
variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] (adj : G ⊣ F) {ι : Type*} (c : ComplexShape ι)

def mapHomologicalComplexAdj : G.mapHomologicalComplex c ⊣ F.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit
    { unit := { app K := { f i := adj.unit.app (K.X i), comm' i j _ := (adj.unit.naturality (K.d i j)).symm }
                naturality := by intros; ext; exact (adj.unit.naturality _) }
      counit := { app K := { f i := adj.counit.app (K.X i), comm' i j _ := (adj.counit.naturality (K.d i j)).symm }
                  naturality := by intros; ext; exact (adj.counit.naturality _) }
      left_triangle := by ext K i; simp
      right_triangle := by ext K i; simp }
end HC

section D
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

def dAdj3c {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (adj : G ⊣ F) :
    G.mapDerivedCategory ⊣ F.mapDerivedCategory :=
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
    G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
    F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  (mapHomologicalComplexAdj adj (.up ℤ)).localization DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso B (.up ℤ)) _ _

variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma exists_iso_Q_obj (K : DerivedCategory A) : ∃ K' : CochainComplex A ℤ, Nonempty (K ≅ DerivedCategory.Q.obj K') :=
  ⟨DerivedCategory.Q.objPreimage K, ⟨(DerivedCategory.Q.objObjPreimageIso K).symm⟩⟩

lemma isZero_mapDerived3c (h : ∀ X, IsZero (F.obj X)) (K : DerivedCategory A) :
    IsZero (F.mapDerivedCategory.obj K) := by
  obtain ⟨K', ⟨e⟩⟩ := exists_iso_Q_obj K
  refine IsZero.of_iso ?_ (F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K')
  refine DerivedCategory.Q.map_isZero (X := (F.mapHomologicalComplex _).obj K') ?_
  exact ⟨fun Y => ⟨⟨⟨0⟩, fun f => by ext i; exact (h _).eq_of_src _ _⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun f => by ext i; exact (h _).eq_of_tgt _ _⟩⟩⟩

lemma mapDerived_isGE3c (K : DerivedCategory A) (a : ℤ) [K.IsGE a] : (F.mapDerivedCategory.obj K).IsGE a := by
  obtain ⟨K', _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE a
  have h' : ∀ i, i < a → IsZero (K'.X i) := fun i hi => K'.isZero_of_isStrictlyGE a i hi
  have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj K') a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi; exact F.map_isZero (h' i hi)
  have e' : DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K') ≅ F.mapDerivedCategory.obj K :=
    (F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K').symm
  exact DerivedCategory.TStructure.t.isGE_of_iso e' a

lemma mapDerived_isLE3c (K : DerivedCategory A) (a : ℤ) [K.IsLE a] : (F.mapDerivedCategory.obj K).IsLE a := by
  obtain ⟨K', _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isLE a
  have h' : ∀ i, a < i → IsZero (K'.X i) := fun i hi => K'.isZero_of_isStrictlyLE a i hi
  have : CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (.up ℤ)).obj K') a := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi; exact F.map_isZero (h' i hi)
  have e' : DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K') ≅ F.mapDerivedCategory.obj K :=
    (F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K').symm
  exact DerivedCategory.TStructure.t.isLE_of_iso e' a
end D

lemma mono_map_of_preserves_injective {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [EnoughInjectives D] (hR : ∀ I : D, Injective I → Injective (R.obj I)) {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (L.map f) := by
  have := hR _ (Injective.injective_under (L.obj X))
  let g := Injective.factorThru (adj.homEquiv _ _ (Injective.ι (L.obj X))) f
  have : L.map f ≫ (adj.homEquiv _ _).symm g = Injective.ι (L.obj X) := by
    rw [← Adjunction.homEquiv_naturality_left_symm, Injective.comp_factorThru, Equiv.symm_apply_apply]
  have h2 : Mono (L.map f ≫ (adj.homEquiv _ _).symm g) := by rw [this]; infer_instance
  exact mono_of_mono _ ((adj.homEquiv _ _).symm g)

lemma adj_shiftedHom_bijective {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    {L : C ⥤ D} {R : D ⥤ C} [R.CommShift ℤ] (adj : L ⊣ R) (K : C) (M : D) (n : ℤ) :
    Function.Bijective fun a : ShiftedHom (L.obj K) M n =>
      (ShiftedHom.mk₀ 0 rfl (adj.unit.app K)).comp (a.map R) (add_zero n) := by
  have : (fun a : ShiftedHom (L.obj K) M n =>
      (ShiftedHom.mk₀ 0 rfl (adj.unit.app K)).comp (a.map R) (add_zero n)) =
      fun a => adj.homEquiv _ _ a ≫ (R.commShiftIso n).hom.app M := by
    funext a
    rw [ShiftedHom.mk₀_comp, ShiftedHom.map, Adjunction.homEquiv_unit, Category.assoc]
  rw [this]
  have hb : Function.Bijective (fun b : K ⟶ R.obj (M⟦n⟧) => b ≫ (R.commShiftIso n).hom.app M) :=
    ⟨fun b c h => by simpa using congrArg (· ≫ (R.commShiftIso n).inv.app M) h,
      fun d => ⟨d ≫ (R.commShiftIso n).inv.app M, by simp⟩⟩
  exact hb.comp (adj.homEquiv _ _).bijective
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleCohomologyTheory

lemma isZero_leftAdjoint_obj_of_isZero {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (X : C) (hR : IsZero (R.obj (L.obj X))) : IsZero (L.obj X) := by
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv _ _).injective
  exact hR.eq_of_tgt _ _

lemma bijective_comp_of_isIso {C : Type*} [Category* C] {X Y Z : C} (u : Y ⟶ Z) [IsIso u] :
    Function.Bijective fun b : X ⟶ Y => b ≫ u :=
  ⟨fun b c h => by simpa using congrArg (· ≫ inv u) h, fun d => ⟨d ≫ inv u, by simp⟩⟩

lemma bijective_isIso_comp {C : Type*} [Category* C] {X Y Z : C} (u : X ⟶ Y) [IsIso u] :
    Function.Bijective fun b : Y ⟶ Z => u ≫ b :=
  ⟨fun b c h => by simpa using congrArg (inv u ≫ ·) h, fun d => ⟨inv u ≫ d, by simp⟩⟩

lemma map_bij_of_counit3c {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    {L : C ⥤ D} {R : D ⥤ C} [R.CommShift ℤ] (adj : L ⊣ R) (N B : D) (n : ℤ) [IsIso (adj.counit.app N)] :
    Function.Bijective fun a : ShiftedHom N B n => a.map R := by
  have : (fun a : ShiftedHom N B n => a.map R) = (fun b => b ≫ (R.commShiftIso n).hom.app B) ∘
      (adj.homEquiv _ _) ∘ (fun a => adj.counit.app N ≫ a) := by
    funext a
    simp [ShiftedHom.map, Adjunction.homEquiv_unit, Adjunction.right_triangle_components_assoc]
  rw [this]
  exact (bijective_comp_of_isIso _).comp ((adj.homEquiv _ _).bijective.comp (bijective_isIso_comp _))

section D
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma isIso_of_isIso_app_Q_obj {C : Type*} [Category* C] {H H' : DerivedCategory A ⥤ C} (τ : H ⟶ H')
    (hτ : ∀ K' : CochainComplex A ℤ, IsIso (τ.app (DerivedCategory.Q.obj K'))) : IsIso τ := by
  have : ∀ K, IsIso (τ.app K) := by
    intro K
    obtain ⟨K', ⟨e⟩⟩ := exists_iso_Q_obj K
    have := hτ K'
    have h : τ.app K = H.map e.hom ≫ τ.app _ ≫ H'.map e.inv := by
      rw [τ.naturality_assoc, ← H'.map_comp, e.hom_inv_id, H'.map_id, Category.comp_id]
    rw [h]; infer_instance
  exact NatIso.isIso_of_isIso_app _

lemma dAdj3c_unit_isIso (adj : G ⊣ F) [IsIso adj.unit] : IsIso (dAdj3c adj).unit := by
  apply isIso_of_isIso_app_Q_obj
  intro K'
  have : IsIso ((mapHomologicalComplexAdj adj (.up ℤ)).unit.app K') := by
    have : ∀ i, IsIso (((mapHomologicalComplexAdj adj (.up ℤ)).unit.app K').f i) := fun i => by
      show IsIso (adj.unit.app (K'.X i)); infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  simp only [dAdj3c, Adjunction.localization_unit_app]
  infer_instance

lemma dAdj3c_counit_isIso (adj : G ⊣ F) [IsIso adj.counit] : IsIso (dAdj3c adj).counit := by
  apply isIso_of_isIso_app_Q_obj
  intro K'
  have : IsIso ((mapHomologicalComplexAdj adj (.up ℤ)).counit.app K') := by
    have : ∀ i, IsIso (((mapHomologicalComplexAdj adj (.up ℤ)).counit.app K').f i) := fun i => by
      show IsIso (adj.counit.app (K'.X i)); infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  simp only [dAdj3c, Adjunction.localization_counit_app]
  infer_instance
end D
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits DerivedCategory
noncomputable section
namespace EtaleCohomologyTheory
def Univ3f {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {L : C} {K : D} (φ : F.obj L ⟶ K) : Prop :=
  ∀ M : C, Function.Bijective fun b : M ⟶ L => F.map b ≫ φ
section univ
variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {L : C} {K : D}
theorem bijective_map_comp_of_iso {φ : F.obj L ⟶ K} {M M' : C} (e : M' ≅ M)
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
theorem universal_comp_iso_hom {φ : F.obj L ⟶ K} (h : Univ3f F φ) {K' : D} (e : K ≅ K') : Univ3f F (φ ≫ e.hom) := by
  intro M
  have := (h M)
  refine ⟨fun b₁ b₂ hb => this.1 ?_, fun y => ?_⟩
  · dsimp only at hb ⊢
    simpa [← Category.assoc] using hb
  · obtain ⟨b, hb⟩ := this.2 (y ≫ e.inv)
    dsimp only at hb ⊢
    refine ⟨b, ?_⟩
    rw [← Category.assoc, hb]; simp
theorem univ_iso_comp3f {L' : C} (e : L' ≅ L) {φ : F.obj L ⟶ K} (h : Univ3f F φ) : Univ3f F (F.map e.hom ≫ φ) := by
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
theorem univ_of_essSurj3f {C₀ : Type*} [Category* C₀] (Q : C₀ ⥤ C) [Q.EssSurj] {φ : F.obj L ⟶ K}
    (h : ∀ M₀, Function.Bijective fun b : Q.obj M₀ ⟶ L => F.map b ≫ φ) : Univ3f F φ :=
  fun M => bijective_map_comp_of_iso F (Q.objObjPreimageIso M) (h _)
end univ
section shift
variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
  {L : C} {K : D}
theorem univ_shift3f {φ : F.obj L ⟶ K} (h : Univ3f F φ) (m : ℤ) :
    Univ3f F ((F.commShiftIso m).hom.app L ≫ φ⟦m⟧') := by
  intro M
  refine bijective_map_comp_of_iso F ((shiftFunctorCompIsoId C (-m) m (by omega)).app M) ?_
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
def homologicalComplexUnitApp {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex B c) :
    K ⟶ (G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K) where
  f i := adj.unit.app (K.X i)
  comm' i j _ := (adj.unit.naturality (K.d i j)).symm
def homologicalComplexCounitApp {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) :
    (F.mapHomologicalComplex c).obj ((G.mapHomologicalComplex c).obj K) ⟶ K where
  f i := adj.counit.app (K.X i)
  comm' i j _ := (adj.counit.naturality (K.d i j)).symm
def homologicalComplexAdjunction {ι : Type*} (c : ComplexShape ι) : F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit
  { unit := { app := fun K => homologicalComplexUnitApp adj K
              naturality := fun K L g => by ext i; exact adj.unit.naturality (g.f i) }
    counit := { app := fun K => homologicalComplexCounitApp adj K
                naturality := fun K L g => by ext i; exact adj.counit.naturality (g.f i) }
    left_triangle := by
      ext K i; dsimp [homologicalComplexUnitApp, homologicalComplexCounitApp]; erw [Category.id_comp]; exact adj.left_triangle_components (K.X i)
    right_triangle := by
      ext K i; dsimp [homologicalComplexUnitApp, homologicalComplexCounitApp]; erw [Category.id_comp]; exact adj.right_triangle_components (K.X i) }
end cx
section ki
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
theorem exists_Q_map_eq_of_isKInjective₂ {X L : CochainComplex C ℤ} [L.IsKInjective] (y : Q.obj X ⟶ Q.obj L) :
    ∃ g : X ⟶ L, Q.map g = y := by
  obtain ⟨z, hz⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj X) L).2
      ((quotientCompQhIso C).hom.app X ≫ y ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective z
  refine ⟨g, ?_⟩
  rw [← cancel_epi ((quotientCompQhIso C).hom.app X), ← quotientCompQhIso_hom_naturality, hz]
  simp
theorem homotopy_of_Q_map_eq_of_isKInjective₂ {X L : CochainComplex C ℤ} [L.IsKInjective] {g₁ g₂ : X ⟶ L} (h : Q.map g₁ = Q.map g₂) :
    Nonempty (Homotopy g₁ g₂) := by
  have h' : Qh.map ((HomotopyCategory.quotient C _).map g₁) = Qh.map ((HomotopyCategory.quotient C _).map g₂) := by
    rw [← cancel_mono ((quotientCompQhIso C).hom.app L), quotientCompQhIso_hom_naturality,
      quotientCompQhIso_hom_naturality, h]
  exact ⟨HomotopyCategory.homotopyOfEq _ _ ((CochainComplex.IsKInjective.Qh_map_bijective _ L).1 h')⟩
end ki
section der
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
def derivedCategoryCounit (I : CochainComplex A ℤ) :
    F.mapDerivedCategory.obj (Q.obj ((G.mapHomologicalComplex _).obj I)) ⟶ Q.obj I :=
  F.mapDerivedCategoryFactors.hom.app _ ≫ Q.map ((homologicalComplexAdjunction adj _).counit.app I)
theorem derivedCounit_fac3f {M₀ : CochainComplex B ℤ} (I : CochainComplex A ℤ) (g : M₀ ⟶ (G.mapHomologicalComplex _).obj I) :
    F.mapDerivedCategory.map (Q.map g) ≫ derivedCategoryCounit adj I =
      F.mapDerivedCategoryFactors.hom.app M₀ ≫ Q.map (((homologicalComplexAdjunction adj _).homEquiv _ _).symm g) := by
  rw [derivedCategoryCounit, Adjunction.homEquiv_counit, ← Category.assoc, Functor.mapDerivedCategoryFactors_hom_naturality,
    Category.assoc, Q.map_comp]
theorem univ_derivedCategoryCounit (I : CochainComplex A ℤ) [I.IsKInjective]
    [CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    Univ3f F.mapDerivedCategory (derivedCategoryCounit adj I) := by
  refine univ_of_essSurj3f _ Q (fun M₀ => ⟨fun b₁ b₂ hb => ?_, fun y => ?_⟩)
  · obtain ⟨g₁, rfl⟩ := exists_Q_map_eq_of_isKInjective₂ b₁
    obtain ⟨g₂, rfl⟩ := exists_Q_map_eq_of_isKInjective₂ b₂
    dsimp only at hb
    rw [derivedCounit_fac3f, derivedCounit_fac3f, cancel_epi] at hb
    obtain ⟨H⟩ := homotopy_of_Q_map_eq_of_isKInjective₂ hb
    have k₁ := (Adjunction.homEquiv_unit (homologicalComplexAdjunction adj (ComplexShape.up ℤ)) _ _ (((homologicalComplexAdjunction adj _).homEquiv _ _).symm g₁))
    have k₂ := (Adjunction.homEquiv_unit (homologicalComplexAdjunction adj (ComplexShape.up ℤ)) _ _ (((homologicalComplexAdjunction adj _).homEquiv _ _).symm g₂))
    rw [Equiv.apply_symm_apply] at k₁ k₂
    rw [k₁, k₂]
    exact Q_map_eq_of_homotopy (h := (G.mapHomotopy H).compLeft _)
  · obtain ⟨c, hc⟩ := exists_Q_map_eq_of_isKInjective₂ (F.mapDerivedCategoryFactors.inv.app M₀ ≫ y)
    refine ⟨Q.map ((homologicalComplexAdjunction adj _).homEquiv _ _ c), ?_⟩
    dsimp only
    rw [derivedCounit_fac3f, Equiv.symm_apply_apply, hc]
    simp
end der
theorem univ_unique3f {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {L L' : C} {K : D}
    {φ : F.obj L ⟶ K} {φ' : F.obj L' ⟶ K} (h : Univ3f F φ) (h' : Univ3f F φ') :
    ∃ e : L ≅ L', F.map e.hom ≫ φ' = φ := by
  obtain ⟨b, hb⟩ := (h' L).2 φ
  obtain ⟨b', hb'⟩ := (h L').2 φ'
  dsimp only at hb hb'
  refine ⟨⟨b, b', (h L).1 ?_, (h' L').1 ?_⟩, hb⟩
  · dsimp only; rw [Functor.map_comp, Category.assoc, hb', hb, F.map_id, Category.id_comp]
  · dsimp only; rw [Functor.map_comp, Category.assoc, hb, hb', F.map_id, Category.id_comp]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits DerivedCategory
noncomputable section
namespace EtaleCohomologyTheory
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {T : A ⥤ C} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
omit [HasDerivedCategory A] [HasDerivedCategory B] in
theorem strictGE3f (H : A ⥤ B) [H.Additive] (J : CochainComplex A ℤ) (n : ℤ) [J.IsStrictlyGE n] :
    CochainComplex.IsStrictlyGE ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro j hj
  exact H.map_isZero (CochainComplex.isZero_of_isStrictlyGE J n j hj)
def complexCompTransformation (τ : F ⋙ G ⟶ T) (N : CochainComplex A ℤ) :
    (G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj N) ⟶ (T.mapHomologicalComplex _).obj N :=
  (NatTrans.mapHomologicalComplex τ _).app N
theorem dCompNat3f (e : F ⋙ G ≅ T) (N : CochainComplex A ℤ) :
    (dComp F G ≪≫ dNatIso e).hom.app (Q.obj N) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app N) ≫
        G.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (complexCompTransformation F G e.hom N) ≫
        T.mapDerivedCategoryFactors.inv.app N := by
  have h1 := congr_app (whiskerLeft_derivedComp F G) N
  have h2 := congr_app (whiskerLeft_derivedNatTrans e.hom) N
  have e0 : (mapHomologicalComplexCompHom F G).app N = 𝟙 _ := by ext; simp [mapHomologicalComplexCompHom]
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app, e0, Functor.associator_inv_app,
    Functor.associator_hom_app] at h1 h2
  show (dComp F G).hom.app (Q.obj N) ≫ (dNat e.hom).app (Q.obj N) = _
  rw [h1, h2]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Q.map_id, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl
end
section
variable {A A' B B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A] [Abelian B]
  [Abelian A'] [Abelian B'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A']
  [HasDerivedCategory B']
  {P : A ⥤ B} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {P' : A' ⥤ B'} [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  {G : A ⥤ A'} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {G' : B ⥤ B'} [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {T : A ⥤ B'} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {p : B ⥤ A} [p.Additive] {p' : B' ⥤ A'} [p'.Additive] (a : P ⊣ p) (a' : P' ⊣ p')
  (e₁ : G ⋙ P' ≅ T) (e₂ : P ⋙ G' ≅ T)
def adjunctionBaseChangeMap (F : B) : G.obj (p.obj F) ⟶ p'.obj (G'.obj F) :=
  a'.homEquiv _ _ (e₁.hom.app (p.obj F) ≫ e₂.inv.app (p.obj F) ≫ G'.map (a.counit.app F))
def complexBaseChangeMap (I : CochainComplex B ℤ) :
    (G.mapHomologicalComplex _).obj ((p.mapHomologicalComplex _).obj I) ⟶
      (p'.mapHomologicalComplex _).obj ((G'.mapHomologicalComplex _).obj I) :=
  (homologicalComplexAdjunction a' _).homEquiv _ _ (complexCompTransformation G P' e₁.hom _ ≫ (NatTrans.mapHomologicalComplex e₂.inv _).app _ ≫
    (G'.mapHomologicalComplex _).map ((homologicalComplexAdjunction a _).counit.app I))
omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A'] [HasDerivedCategory B'] in
theorem complexBaseChangeMap_isIso (h : ∀ F, IsIso (adjunctionBaseChangeMap a a' e₁ e₂ F)) (I : CochainComplex B ℤ) :
    IsIso (complexBaseChangeMap a a' e₁ e₂ I) := by
  have : ∀ i, IsIso ((complexBaseChangeMap a a' e₁ e₂ I).f i) := fun i => by
    have : (complexBaseChangeMap a a' e₁ e₂ I).f i = adjunctionBaseChangeMap a a' e₁ e₂ (I.X i) := by
      rw [complexBaseChangeMap, adjunctionBaseChangeMap, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]; rfl
    rw [this]; exact h _
  exact HomologicalComplex.Hom.isIso_of_components _
theorem complexBaseChangeMap_comp_derivedCategoryCounit (I : CochainComplex B ℤ) :
    (dComp G P' ≪≫ dNatIso e₁).hom.app _ ≫ (dComp P G' ≪≫ dNatIso e₂).inv.app _ ≫
      G'.mapDerivedCategory.map (derivedCategoryCounit a I) =
    P'.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (complexBaseChangeMap a a' e₁ e₂ I)) ≫
      derivedCategoryCounit a' _ ≫ G'.mapDerivedCategoryFactors.inv.app I := by
  set N := (p.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have k : (dComp P G' ≪≫ dNatIso e₂).hom.app (Q.obj N) ≫ T.mapDerivedCategoryFactors.hom.app N ≫
      Q.map ((NatTrans.mapHomologicalComplex e₂.inv _).app N) ≫ Q.map ((G'.mapHomologicalComplex _).map
        ((homologicalComplexAdjunction a _).counit.app I)) ≫ G'.mapDerivedCategoryFactors.inv.app I =
      G'.mapDerivedCategory.map (derivedCategoryCounit a I) := by
    have z : complexCompTransformation P G' e₂.hom N ≫ (NatTrans.mapHomologicalComplex e₂.inv _).app N = 𝟙 _ := by
      ext i; exact e₂.hom_inv_id_app _
    rw [dCompNat3f]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Q.map_comp_assoc (complexCompTransformation P G' e₂.hom N), z, Q.map_id, Category.id_comp, derivedCategoryCounit, Functor.map_comp]
    congr 1
    rw [← Category.assoc, ← Functor.mapDerivedCategoryFactors_hom_naturality]
    simp
  rw [← k, Iso.inv_hom_id_app_assoc, dCompNat3f, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (P'.mapDerivedCategory.map (Q.map _)), derivedCounit_fac3f, complexBaseChangeMap, Equiv.symm_apply_apply]
  simp only [Category.assoc, Functor.map_comp]
  erw [Iso.inv_hom_id_app_assoc]
theorem universal_mapDerivedCategory_baseChange [EnoughInjectives B] (h : ∀ F, IsIso (adjunctionBaseChangeMap a a' e₁ e₂ F))
    (hI : ∀ I : B, Injective I → Injective (G'.obj I)) (K : DerivedCategory B) (n : ℤ) [K.IsGE n]
    {L : DerivedCategory A} (φ : P.mapDerivedCategory.obj L ⟶ K) (hφ : Univ3f P.mapDerivedCategory φ) :
    Univ3f P'.mapDerivedCategory ((dComp G P' ≪≫ dNatIso e₁).hom.app L ≫ (dComp P G' ≪≫ dNatIso e₂).inv.app L ≫
      G'.mapDerivedCategory.map φ) := by
  obtain ⟨K₀, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K n
  obtain ⟨I, i, _, hI₀, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K₀ n
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I n
  have := strictGE3f p I n
  have := strictGE3f G' I n
  have := strictGE3f p' ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) n
  have h1 : ∀ j, Injective (((p.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X j) :=
    fun j => Adjunction.map_injective a (I.X j) (hI₀ j)
  have h2 : ∀ j, Injective (((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X j) :=
    fun j => hI _ (hI₀ j)
  have h3 : ∀ j, Injective (((p'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).X j) :=
    fun j => Adjunction.map_injective a' _ (h2 j)
  have : CochainComplex.IsKInjective ((p.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    CochainComplex.isKInjective_of_injective _ n
  have : CochainComplex.IsKInjective ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    CochainComplex.isKInjective_of_injective _ n
  have : CochainComplex.IsKInjective ((p'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    CochainComplex.isKInjective_of_injective _ n
  let e' : Q.obj I ≅ K := (asIso (Q.map i)).symm ≪≫ e.symm
  obtain ⟨b, hb⟩ := univ_unique3f _ hφ (universal_comp_iso_hom _ (univ_derivedCategoryCounit a I) e')
  have := complexBaseChangeMap_isIso a a' e₁ e₂ h I
  have U := univ_iso_comp3f _ (G.mapDerivedCategory.mapIso b ≪≫ G.mapDerivedCategoryFactors.app _ ≪≫
    asIso (Q.map (complexBaseChangeMap a a' e₁ e₂ I))) (universal_comp_iso_hom _ (univ_derivedCategoryCounit a'
      ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
      ((G'.mapDerivedCategoryFactors.app I).symm ≪≫ G'.mapDerivedCategory.mapIso e'))
  convert U using 1
  have n1 := (dComp G P' ≪≫ dNatIso e₁).hom.naturality b.hom
  have n2 := (dComp P G' ≪≫ dNatIso e₂).inv.naturality b.hom
  have n3 := complexBaseChangeMap_comp_derivedCategoryCounit a a' e₁ e₂ I
  rw [← hb, Functor.map_comp, Functor.map_comp]
  simp only [Functor.comp_map] at n1 n2
  rw [← reassoc_of% n2, ← reassoc_of% n1, reassoc_of% n3]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, asIso_hom,
    Functor.map_comp, Category.assoc]
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {U X : SmallScheme₂} (u : U ⟶ X) [Etale u]
def etMap : U.Etale ⥤ X.Etale where
  obj V := Scheme.Etale.mk (eh V ≫ u)
  map {V W} a := etaleHomMk a.left (by show a.left ≫ eh W ≫ u = eh V ≫ u; rw [← Category.assoc, e_w])
  map_id _ := e_ext rfl
  map_comp _ _ := e_ext rfl
set_option backward.isDefEq.respectTransparency false in
def etAdj : etMap u ⊣ bcE u := Adjunction.mkOfHomEquiv
  { homEquiv V W :=
      { toFun a := etaleHomMk ((etaleBaseChange_isPullback u W).lift a.left (eh V) (e_w a)) ((etaleBaseChange_isPullback u W).lift_snd _ _ _)
        invFun b := etaleHomMk (b.left ≫ etaleBaseChangeFst u W) (by
          show (b.left ≫ etaleBaseChangeFst u W) ≫ eh W = eh V ≫ u
          rw [Category.assoc, (etaleBaseChange_isPullback u W).w, ← Category.assoc, e_w])
        left_inv a := e_ext ((etaleBaseChange_isPullback u W).lift_fst _ _ _)
        right_inv b := e_ext ((etaleBaseChange_isPullback u W).hom_ext ((etaleBaseChange_isPullback u W).lift_fst _ _ _)
          (((etaleBaseChange_isPullback u W).lift_snd _ _ _).trans (e_w b).symm)) }
    homEquiv_naturality_left_symm a b := e_ext (Category.assoc _ _ _)
    homEquiv_naturality_right {V W W'} a b := e_ext ((etaleBaseChange_isPullback u W').hom_ext
      (((etaleBaseChange_isPullback u W').lift_fst _ _ _).trans (by
        show a.left ≫ b.left = ((etaleBaseChange_isPullback u W).lift a.left (eh V) (e_w a) ≫ ((bcE u).map b).left) ≫ etaleBaseChangeFst u W'
        rw [Category.assoc, etaleBaseChange_map_fst, ← Category.assoc]
        exact (congrArg (· ≫ b.left) ((etaleBaseChange_isPullback u W).lift_fst _ _ _)).symm))
      (((etaleBaseChange_isPullback u W').lift_snd _ _ _).trans (by
        show eh V = ((etaleBaseChange_isPullback u W).lift a.left (eh V) (e_w a) ≫ ((bcE u).map b).left) ≫ eh ((bcE u).obj W')
        rw [Category.assoc, e_w]
        exact ((etaleBaseChange_isPullback u W).lift_snd _ _ _).symm))) }
lemma etMap_cover : CoverPreserving U.smallEtaleTopology X.smallEtaleTopology (etMap u) := by
  constructor
  intro V S hS
  obtain ⟨ι, T, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  exact hS
set_option backward.isDefEq.respectTransparency false in
instance : (etMap u).IsContinuous U.smallEtaleTopology X.smallEtaleTopology := by
  refine Functor.isContinuous_of_coverPreserving ⟨fun F Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h => ?_⟩ (etMap_cover u)
  have h0 : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left := congrArg (fun a => a.left) h
  have hw : f₂.left ≫ eh Y₂ = f₁.left ≫ eh Y₁ := by
    rw [← e_w g₁, ← e_w g₂, ← Category.assoc, ← Category.assoc, h0]
  have h1 : Etale (show W.left ⟶ Y₁.left from f₁.left) := inferInstanceAs (Etale f₁.left)
  have : Etale (f₁.left ≫ eh Y₁) := inferInstance
  let W' : U.Etale := Scheme.Etale.mk (f₁.left ≫ eh Y₁)
  let a₁ : W' ⟶ Y₁ := etaleHomMk f₁.left rfl
  let a₂ : W' ⟶ Y₂ := etaleHomMk f₂.left hw
  let c : W ⟶ (etMap u).obj W' := etaleHomMk (𝟙 _)
    ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (e_w f₁)))
  have e1 : f₁ = c ≫ (etMap u).map a₁ := e_ext (Category.id_comp _).symm
  have e2 : f₂ = c ≫ (etMap u).map a₂ := e_ext (Category.id_comp _).symm
  have e3 : a₁ ≫ g₁ = a₂ ≫ g₂ := e_ext h0
  rw [e1, e2]
  simp only [op_comp, Functor.map_comp, types_comp_apply]
  exact congrArg _ (hx a₁ a₂ hg₁ hg₂ e3)
variable (Λ : Type) [CommRing Λ]
def restr : Sh Λ X ⥤ Sh Λ U := (etMap u).sheafPushforwardContinuous _ _ _
def restrAdj : restr u Λ ⊣ push Λ u := (etAdj u).sheafPushforwardContinuous _ _
def etalePullbackIsoRestrict : pb Λ u ≅ restr u Λ := (etalePullbackPushAdj Λ u).leftAdjointUniq (restrAdj u Λ)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {T S X Y : SmallScheme₂}
def δ3b (U : X.Etale) : top U.left ⟶ (bcE (eh U)).obj U :=
  etaleHomMk (pullback.lift (𝟙 U.left) (𝟙 U.left) rfl) (pullback.lift_snd _ _ _)
@[reassoc (attr := simp)] lemma δ3b_fst (U : X.Etale) : (δ3b U).left ≫ etaleBaseChangeFst (eh U) U = 𝟙 _ := pullback.lift_fst _ _ _
def eTop3b (U : X.Etale) : U ≅ (etMap (eh U)).obj (top U.left) where
  hom := etaleHomMk (𝟙 U.left) (by show 𝟙 _ ≫ (𝟙 _ ≫ eh U) = eh U; rw [Category.id_comp, Category.id_comp])
  inv := etaleHomMk (𝟙 U.left) (by show 𝟙 _ ≫ eh U = 𝟙 _ ≫ eh U; rfl)
  hom_inv_id := e_ext (Category.id_comp _)
  inv_hom_id := e_ext (Category.id_comp _)
variable (Λ) in
def sectionsToPullbackGlobal (H : Sh Λ X) (U : X.Etale) : H.obj.obj (op U) ⟶ (Γ' Λ U.left).obj ((pb Λ (eh U)).obj H) :=
  ((etalePullbackPushAdj Λ (eh U)).unit.app H).hom.app (op U) ≫ ((pb Λ (eh U)).obj H).obj.map (δ3b U).op
variable (Λ) in
def pullbackGlobalSectionsIso (H : Sh Λ X) (U : X.Etale) : (Γ' Λ U.left).obj ((pb Λ (eh U)).obj H) ≅ H.obj.obj (op U) :=
  (Γ' Λ U.left).mapIso ((etalePullbackIsoRestrict (eh U) Λ).app H) ≪≫ H.obj.mapIso (eTop3b U).op
lemma restrAdj_unit_app_app (u : T ⟶ X) [Etale u] (H : Sh Λ X) (U : X.Etale) :
    ((restrAdj u Λ).unit.app H).hom.app (op U) = H.obj.map ((etAdj u).counit.app U).op := by
  rfl
set_option backward.isDefEq.respectTransparency false in
lemma sectionsToPullbackGlobal_comp_iso_hom (H : Sh Λ X) (U : X.Etale) : sectionsToPullbackGlobal Λ H U ≫ (pullbackGlobalSectionsIso Λ H U).hom = 𝟙 _ := by
  have hu : ((etalePullbackPushAdj Λ (eh U)).unit.app H).hom.app (op U) ≫
      ((etalePullbackIsoRestrict (eh U) Λ).hom.app H).hom.app (op ((bcE (eh U)).obj U)) =
      H.obj.map ((etAdj (eh U)).counit.app U).op :=
    congrArg (fun φ : H ⟶ (push Λ (eh U)).obj ((restr (eh U) Λ).obj H) => φ.hom.app (op U))
    (Adjunction.unit_leftAdjointUniq_hom_app (etalePullbackPushAdj Λ (eh U)) (restrAdj (eh U) Λ) H)
  have hn := ((etalePullbackIsoRestrict (eh U) Λ).hom.app H).hom.naturality (δ3b U).op
  simp only [sectionsToPullbackGlobal, pullbackGlobalSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.op_hom, Category.assoc]
  erw [Γ'_map, reassoc_of% hn, reassoc_of% hu]
  have : ((eTop3b U).hom ≫ (etMap (eh U)).map (δ3b U)) ≫ (etAdj (eh U)).counit.app U = 𝟙 U :=
    e_ext (show (𝟙 _ ≫ (δ3b U).left) ≫ etaleBaseChangeFst (eh U) U = 𝟙 _ from
      (congrArg (· ≫ etaleBaseChangeFst (eh U) U) (Category.id_comp _)).trans (δ3b_fst U))
  show H.obj.map ((etAdj (eh U)).counit.app U).op ≫ H.obj.map ((etMap (eh U)).map (δ3b U)).op ≫
    H.obj.map (eTop3b U).hom.op = _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp, this, op_id]
  exact H.obj.map_id _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {T S X Y : SmallScheme₂}
variable (Λ) in
def sigEquiv3b (H : Sh Λ X) (U : X.Etale) : H.obj.obj (op U) ≃ₗ[Λ] (Γ' Λ U.left).obj ((pb Λ (eh U)).obj H) :=
  (pullbackGlobalSectionsIso Λ H U).toLinearEquiv.symm
lemma sigEquiv3b_apply (H : Sh Λ X) (U : X.Etale) (g) : sigEquiv3b Λ H U g = (sectionsToPullbackGlobal Λ H U).hom g := by
  apply (pullbackGlobalSectionsIso Λ H U).toLinearEquiv.injective
  rw [sigEquiv3b, LinearEquiv.apply_symm_apply]
  exact (congrArg (fun φ => φ.hom g) (sectionsToPullbackGlobal_comp_iso_hom H U)).symm
set_option backward.isDefEq.respectTransparency false in
lemma sectionsToPullbackGlobal_naturality {H H' : Sh Λ X} (g : H ⟶ H') (U : X.Etale) :
    g.hom.app (op U) ≫ sectionsToPullbackGlobal Λ H' U = sectionsToPullbackGlobal Λ H U ≫ (Γ' Λ U.left).map ((pb Λ (eh U)).map g) := by
  have h1 : g.hom.app (op U) ≫ ((etalePullbackPushAdj Λ (eh U)).unit.app H').hom.app (op U) =
      ((etalePullbackPushAdj Λ (eh U)).unit.app H).hom.app (op U) ≫ ((pb Λ (eh U)).map g).hom.app (op ((bcE (eh U)).obj U)) :=
    congrArg (fun φ : H ⟶ (push Λ (eh U)).obj ((pb Λ (eh U)).obj H') => φ.hom.app (op U))
      ((etalePullbackPushAdj Λ (eh U)).unit.naturality g)
  rw [sectionsToPullbackGlobal, sectionsToPullbackGlobal, Γ'_map, ← Category.assoc, h1, Category.assoc, Category.assoc]
  congr 1
  exact (((pb Λ (eh U)).map g).hom.naturality (δ3b U).op).symm
set_option backward.isDefEq.respectTransparency false in
lemma etalePullbackPushAdj_unit_pbComp (p : T ⟶ S) (q : S ⟶ Y) (qp : T ⟶ Y) (h : p ≫ q = qp) (G : Sh Λ Y) (V : Y.Etale) :
    ((etalePullbackPushAdj Λ q).unit.app G).hom.app (op V) ≫ ((etalePullbackPushAdj Λ p).unit.app ((pb Λ q).obj G)).hom.app (op ((bcE q).obj V)) ≫
      ((pbComp Λ p q qp h).hom.app G).hom.app (op ((bcE p).obj ((bcE q).obj V))) =
    ((etalePullbackPushAdj Λ qp).unit.app G).hom.app (op V) ≫ ((pb Λ qp).obj G).obj.map ((etaleBaseChangeCompIso p q qp h).hom.app V).op := by
  have e := unit_conjugateEquiv (etalePullbackPushAdj Λ qp) ((etalePullbackPushAdj Λ q).comp (etalePullbackPushAdj Λ p)) (pbComp Λ p q qp h).hom G
  rw [conj_pbComp, Adjunction.comp_unit_app] at e
  have e2 := congrArg (fun φ : G ⟶ (push Λ q).obj ((push Λ p).obj ((pb Λ qp).obj G)) => φ.hom.app (op V)) e
  exact e2.symm
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {T S X Y : SmallScheme₂}
lemma pushGlobalSections_hom_app (f : X ⟶ Y) (F : Sh Λ X) : (pushΓ Λ f).hom.app F = F.obj.map (etaleBaseChangeTopIso f).inv.op := rfl
set_option backward.isDefEq.respectTransparency false in
lemma unit_app_diagonal_of_lift (U : Y.Etale) (b : T ⟶ U.left) (w : T ⟶ Y) (h : b ≫ eh U = w) (G : Sh Λ Y) :
    sectionsToPullbackGlobal Λ G U ≫ (Γ' Λ U.left).map ((etalePullbackPushAdj Λ b).homEquiv _ _ ((pbComp Λ b (eh U) w h).hom.app G)) ≫
      (pushΓ Λ b).hom.app ((pb Λ w).obj G) =
    ((etalePullbackPushAdj Λ w).unit.app G).hom.app (op U) ≫
      ((pb Λ w).obj G).obj.map ((etaleBaseChangeTopIso b).inv ≫ (bcE b).map (δ3b U) ≫ (etaleBaseChangeCompIso b (eh U) w h).hom.app U).op := by
  have n1 : ((pb Λ (eh U)).obj G).obj.map (δ3b U).op ≫
      ((etalePullbackPushAdj Λ b).unit.app ((pb Λ (eh U)).obj G)).hom.app (op (top U.left)) =
      ((etalePullbackPushAdj Λ b).unit.app ((pb Λ (eh U)).obj G)).hom.app (op ((bcE (eh U)).obj U)) ≫
      ((pb Λ b).obj ((pb Λ (eh U)).obj G)).obj.map ((bcE b).map (δ3b U)).op :=
    ((etalePullbackPushAdj Λ b).unit.app ((pb Λ (eh U)).obj G)).hom.naturality (δ3b U).op
  have n2 : ((pb Λ b).obj ((pb Λ (eh U)).obj G)).obj.map ((bcE b).map (δ3b U)).op ≫
      ((pbComp Λ b (eh U) w h).hom.app G).hom.app (op ((bcE b).obj (top U.left))) =
      ((pbComp Λ b (eh U) w h).hom.app G).hom.app (op ((bcE b).obj ((bcE (eh U)).obj U))) ≫
      ((pb Λ w).obj G).obj.map ((bcE b).map (δ3b U)).op :=
    ((pbComp Λ b (eh U) w h).hom.app G).hom.naturality ((bcE b).map (δ3b U)).op
  have gl := etalePullbackPushAdj_unit_pbComp b (eh U) w h G U
  show ((etalePullbackPushAdj Λ (eh U)).unit.app G).hom.app (op U) ≫ ((pb Λ (eh U)).obj G).obj.map (δ3b U).op ≫
      ((etalePullbackPushAdj Λ b).unit.app ((pb Λ (eh U)).obj G)).hom.app (op (top U.left)) ≫
      ((pbComp Λ b (eh U) w h).hom.app G).hom.app (op ((bcE b).obj (top U.left))) ≫
      ((pb Λ w).obj G).obj.map (etaleBaseChangeTopIso b).inv.op = _
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% gl]
  simp only [op_comp, CategoryTheory.Functor.map_comp, Category.assoc]
set_option backward.isDefEq.respectTransparency false in
lemma unit_app_diagonal_comp (U : Y.Etale) (U' : X.Etale) (f : X ⟶ Y) (L : U' ⟶ (bcE f).obj U) (G : Sh Λ Y) :
    ((etalePullbackPushAdj Λ f).unit.app G).hom.app (op U) ≫ ((pb Λ f).obj G).obj.map L.op ≫ sectionsToPullbackGlobal Λ ((pb Λ f).obj G) U' ≫
      (Γ' Λ U'.left).map ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).hom.app G) =
    ((etalePullbackPushAdj Λ (eh U' ≫ f)).unit.app G).hom.app (op U) ≫ ((pb Λ (eh U' ≫ f)).obj G).obj.map
      (δ3b U' ≫ (bcE (eh U')).map L ≫ (etaleBaseChangeCompIso (eh U') f (eh U' ≫ f) rfl).hom.app U).op := by
  have n1 : ((pb Λ f).obj G).obj.map L.op ≫ ((etalePullbackPushAdj Λ (eh U')).unit.app ((pb Λ f).obj G)).hom.app (op U') =
      ((etalePullbackPushAdj Λ (eh U')).unit.app ((pb Λ f).obj G)).hom.app (op ((bcE f).obj U)) ≫
      ((pb Λ (eh U')).obj ((pb Λ f).obj G)).obj.map ((bcE (eh U')).map L).op :=
    ((etalePullbackPushAdj Λ (eh U')).unit.app ((pb Λ f).obj G)).hom.naturality L.op
  have n2 : ((pb Λ (eh U')).obj ((pb Λ f).obj G)).obj.map (δ3b U' ≫ (bcE (eh U')).map L).op ≫
      ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).hom.app G).hom.app (op (top U'.left)) =
      ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).hom.app G).hom.app (op ((bcE (eh U')).obj ((bcE f).obj U))) ≫
      ((pb Λ (eh U' ≫ f)).obj G).obj.map (δ3b U' ≫ (bcE (eh U')).map L).op :=
    ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).hom.app G).hom.naturality (δ3b U' ≫ (bcE (eh U')).map L).op
  have gl := etalePullbackPushAdj_unit_pbComp (eh U') f (eh U' ≫ f) rfl G U
  show ((etalePullbackPushAdj Λ f).unit.app G).hom.app (op U) ≫ ((pb Λ f).obj G).obj.map L.op ≫
      ((etalePullbackPushAdj Λ (eh U')).unit.app ((pb Λ f).obj G)).hom.app (op U') ≫
      ((pb Λ (eh U')).obj ((pb Λ f).obj G)).obj.map (δ3b U').op ≫
      ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).hom.app G).hom.app (op (top U'.left)) = _
  rw [reassoc_of% n1, ← CategoryTheory.Functor.map_comp_assoc, ← op_comp, n2, reassoc_of% gl]
  simp only [op_comp, CategoryTheory.Functor.map_comp, Category.assoc]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {U X : SmallScheme₂} (h : U ⟶ X) [Etale h] (Λ : Type) [CommRing Λ]

instance : PreservesLimitsOfSize.{0,0} (restr h Λ) := by
  have : PreservesLimitsOfSize.{0,0} (restr h Λ ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfSize.{0,0}
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (etMap h).op))
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)
instance : (restr h Λ).IsRightAdjoint := special_adjoint_functor_theorem_grothendieckAbelian _
instance : (restr h Λ).Additive := Functor.additive_of_preserves_binary_products _
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) hasLimSh (U : SmallScheme₂) : HasLimitsOfSize.{0,0} (Sh Λ U) := inferInstance
instance (priority := high) hasProdSh (U : SmallScheme₂) (ι : Type) : HasLimitsOfShape (Discrete ι) (Sh Λ U) :=
  (hasLimSh Λ U).has_limits_of_shape _
instance : ((etMap h).sheafPushforwardContinuous (ModuleCat.{0} Λ) U.smallEtaleTopology
  X.smallEtaleTopology).IsRightAdjoint := inferInstanceAs (restr h Λ).IsRightAdjoint
def etaleLowerShriek : Sh Λ U ⥤ Sh Λ X := (etMap h).sheafPullback _ _ _
def shriekRestrictAdj : etaleLowerShriek h Λ ⊣ restr h Λ := (etMap h).sheafAdjunctionContinuous _ _ _
instance : (etaleLowerShriek h Λ).IsLeftAdjoint := (shriekRestrictAdj h Λ).isLeftAdjoint
instance : (etaleLowerShriek h Λ).Additive := (shriekRestrictAdj h Λ).left_adjoint_additive
instance : PreservesFiniteColimits (etaleLowerShriek h Λ) := inferInstance

section sky
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

def GeometricPointLift := {y : Spec (.of Ω) ⟶ U // y ≫ h = x}

variable {h x}
def fibUp {y : GeometricPointLift h x} {W : U.Etale} (s : (Scheme.pointSmallEtale y.1).fiber.obj W) :
    (Scheme.pointSmallEtale x).fiber.obj ((etMap h).obj W) :=
  Over.homMk s.left (by
    have e : s.left ≫ eh W = y.1 := Over.w s
    show s.left ≫ eh W ≫ h = x
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) e).trans y.2))

def liftOfFiberPoint {W : U.Etale} (t : (Scheme.pointSmallEtale x).fiber.obj ((etMap h).obj W)) : GeometricPointLift h x :=
  ⟨t.left ≫ eh W, by
    have e : t.left ≫ eh W ≫ h = x := Over.w t
    exact (Category.assoc _ _ _).trans e⟩

def fibDown {W : U.Etale} (t : (Scheme.pointSmallEtale x).fiber.obj ((etMap h).obj W)) :
    (Scheme.pointSmallEtale (liftOfFiberPoint t).1).fiber.obj W :=
  Over.homMk t.left rfl

lemma fibUp_down {W : U.Etale} (t : (Scheme.pointSmallEtale x).fiber.obj ((etMap h).obj W)) :
    fibUp (fibDown t) = t := Over.OverMorphism.ext rfl

lemma fibUp_map {y : GeometricPointLift h x} {W W' : U.Etale} (g : W ⟶ W') (s : (Scheme.pointSmallEtale y.1).fiber.obj W) :
    (Scheme.pointSmallEtale x).fiber.map ((etMap h).map g) (fibUp s) =
      fibUp ((Scheme.pointSmallEtale y.1).fiber.map g s) := Over.OverMorphism.ext rfl

variable (h x) (M : ModuleCat.{0} Λ)

abbrev RS : Sh Λ U := (restr h Λ).obj ((Scheme.pointSmallEtale x).skyscraperSheaf M)
abbrev PS : Sh Λ U := ∏ᶜ fun y : GeometricPointLift h x => (Scheme.pointSmallEtale y.1).skyscraperSheaf M

def restrictSkyscraperProjApp (y : GeometricPointLift h x) (W : U.Etaleᵒᵖ) :
    (RS h Λ x M).obj.obj W ⟶ ((Scheme.pointSmallEtale y.1).skyscraperSheaf M).obj.obj W :=
  Pi.lift fun s => Pi.π (fun _ => M) (fibUp s)

lemma restrictSkyscraperProjApp_nat (y : GeometricPointLift h x) (W W' : U.Etaleᵒᵖ) (g : W ⟶ W') :
    (RS h Λ x M).obj.map g ≫ restrictSkyscraperProjApp h Λ x M y W' =
      restrictSkyscraperProjApp h Λ x M y W ≫ ((Scheme.pointSmallEtale y.1).skyscraperSheaf M).obj.map g := by
  apply Pi.hom_ext; intro s
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  erw [CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  have e1 : (RS h Λ x M).obj.map g ≫ Pi.π (fun _ => M) (fibUp s) = Pi.π (fun _ => M)
      ((Scheme.pointSmallEtale x).fiber.map ((etMap h).map g.unop) (fibUp s)) := by
    erw [Pi.map'_comp_π]; exact Category.comp_id _
  have e2 : ((Scheme.pointSmallEtale y.1).skyscraperSheaf M).obj.map g ≫ Pi.π (fun _ => M) s =
      Pi.π (fun _ => M) ((Scheme.pointSmallEtale y.1).fiber.map g.unop s) := by
    erw [Pi.map'_comp_π]; exact Category.comp_id _
  rw [e1]
  erw [e2, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  congr 1

def aY (y : GeometricPointLift h x) : RS h Λ x M ⟶ (Scheme.pointSmallEtale y.1).skyscraperSheaf M :=
  ⟨{ app := restrictSkyscraperProjApp h Λ x M y, naturality := restrictSkyscraperProjApp_nat h Λ x M y }⟩

omit [Etale h] in
lemma piπ_transport {y₁ y₂ : GeometricPointLift h x} (e : y₁ = y₂) (W : U.Etale)
    (s₁ : (Scheme.pointSmallEtale y₁.1).fiber.obj W) (s₂ : (Scheme.pointSmallEtale y₂.1).fiber.obj W)
    (hs : s₁.left = s₂.left) :
    (Pi.π (fun y : GeometricPointLift h x => (Scheme.pointSmallEtale y.1).skyscraperSheaf M) y₁).hom.app (op W) ≫
      Pi.π (fun _ => M) s₁ =
    (Pi.π (fun y : GeometricPointLift h x => (Scheme.pointSmallEtale y.1).skyscraperSheaf M) y₂).hom.app (op W) ≫
      Pi.π (fun _ => M) s₂ := by
  subst e
  obtain rfl : s₁ = s₂ := Over.OverMorphism.ext hs
  rfl

def prodSkyscraperToRestrictApp (W : U.Etaleᵒᵖ) : (PS h Λ x M).obj.obj W ⟶ (RS h Λ x M).obj.obj W :=
  Pi.lift fun t => (Pi.π (fun y : GeometricPointLift h x => (Scheme.pointSmallEtale y.1).skyscraperSheaf M)
        (liftOfFiberPoint t)).hom.app W ≫ Pi.π (fun _ => M) (fibDown t)

lemma prodSkyscraperToRestrictApp_nat (W W' : U.Etaleᵒᵖ) (g : W ⟶ W') :
    (PS h Λ x M).obj.map g ≫ prodSkyscraperToRestrictApp h Λ x M W' = prodSkyscraperToRestrictApp h Λ x M W ≫ (RS h Λ x M).obj.map g := by
  apply Pi.hom_ext; intro t
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  erw [CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  have e1 : (RS h Λ x M).obj.map g ≫ Pi.π (fun _ => M) t = Pi.π (fun _ => M)
      ((Scheme.pointSmallEtale x).fiber.map ((etMap h).map g.unop) t) := by
    erw [Pi.map'_comp_π]; exact Category.comp_id _
  erw [e1, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  have n1 := (Pi.π (fun y : GeometricPointLift h x => (Scheme.pointSmallEtale y.1).skyscraperSheaf M) (liftOfFiberPoint t)).hom.naturality g
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [n1]
  have e2 : ((Scheme.pointSmallEtale (liftOfFiberPoint t).1).skyscraperSheaf M).obj.map g ≫ Pi.π (fun _ => M) (fibDown t) =
      Pi.π (fun _ => M) ((Scheme.pointSmallEtale (liftOfFiberPoint t).1).fiber.map g.unop (fibDown t)) := by
    erw [Pi.map'_comp_π]; exact Category.comp_id _
  refine (Category.assoc _ _ _).trans ?_
  erw [e2]
  refine piπ_transport h Λ x M ?_ W.unop _ _ rfl
  apply Subtype.ext
  show t.left ≫ eh W'.unop = (t.left ≫ g.unop.left) ≫ eh W.unop
  exact ((Category.assoc _ _ _).trans (congrArg (t.left ≫ ·) (e_w g.unop))).symm

def bY : PS h Λ x M ⟶ RS h Λ x M := ⟨{ app := prodSkyscraperToRestrictApp h Λ x M, naturality := prodSkyscraperToRestrictApp_nat h Λ x M }⟩

lemma lift_aY_comp_bY_eq_id : Pi.lift (aY h Λ x M) ≫ bY h Λ x M = 𝟙 _ := by
  apply Sheaf.hom_ext; ext W : 2
  apply Pi.hom_ext; intro t
  refine (Category.assoc _ _ _).trans ?_
  erw [CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  refine (Category.assoc _ _ _).symm.trans ?_
  have : (Pi.lift (aY h Λ x M)).hom.app W ≫ (Pi.π (fun y : GeometricPointLift h x =>
      (Scheme.pointSmallEtale y.1).skyscraperSheaf M) (liftOfFiberPoint t)).hom.app W = (aY h Λ x M (liftOfFiberPoint t)).hom.app W :=
    congrArg (fun φ => φ.hom.app W) (CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π (aY h Λ x M) (liftOfFiberPoint t))
  erw [this]
  erw [CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  erw [Category.id_comp]
  rw [fibUp_down]

theorem injective_restrictedSkyscraper (I : ModuleCat.{0} Λ) [Injective I] : Injective (RS h Λ x I) := by
  have : ∀ y : GeometricPointLift h x, Injective ((Scheme.pointSmallEtale y.1).skyscraperSheaf I) := fun y =>
    Injective.injective_of_adjoint (Scheme.pointSmallEtale y.1).skyscraperSheafAdjunction I
  exact Retract.injective ⟨Pi.lift (aY h Λ x I), bY h Λ x I, lift_aY_comp_bY_eq_id h Λ x I⟩

theorem mono_sheafFiber_map_etaleLowerShriek {F G : Sh Λ U} (a : F ⟶ G) [Mono a] :
    Mono ((Scheme.pointSmallEtale x).sheafFiber.map ((etaleLowerShriek h Λ).map a)) :=
  mono_map_of_preserves_injective (L := etaleLowerShriek h Λ ⋙ (Scheme.pointSmallEtale x).sheafFiber)
    ((shriekRestrictAdj h Λ).comp (Scheme.pointSmallEtale x).skyscraperSheafAdjunction)
    (fun I _ => injective_restrictedSkyscraper h Λ x I) a
end sky

instance : (etaleLowerShriek h Λ).PreservesMonomorphisms where
  preserves {F G} a _ := by
    have hP := Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X
    have H := hP.jointlyReflectMonomorphisms (ModuleCat.{0} Λ)
    refine @JointlyReflectMonomorphisms.mono _ _ _ _ _ _ H _ _ ((etaleLowerShriek h Λ).map a) ?_
    rintro ⟨_, ⟨s⟩⟩
    exact mono_sheafFiber_map_etaleLowerShriek h Λ _ a

instance : PreservesFiniteLimits (etaleLowerShriek h Λ) := by
  have : (etaleLowerShriek h Λ).PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact Functor.preservesFiniteLimits_of_preservesHomology _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {U X : SmallScheme₂} (h : U ⟶ X) [Etale h] (Λ : Type) [CommRing Λ]

def shriekPullbackAdj : etaleLowerShriek h Λ ⊣ pb Λ h := (shriekRestrictAdj h Λ).ofNatIsoRight (etalePullbackIsoRestrict h Λ).symm
abbrev derivedShriek : D Λ U ⥤ D Λ X := (etaleLowerShriek h Λ).mapDerivedCategory
def derivedShriekPullbackAdj : derivedShriek h Λ ⊣ derivedEtalePullback Λ h := dAdj3c (shriekPullbackAdj h Λ)

theorem exists_isEtaleShriek_isGE_isLE (K : D Λ U) : ∃ (L : D Λ X) (η : K ⟶ (derivedEtalePullback Λ h).obj L), IsEtaleShriek η ∧
    (∀ a, K.IsGE a → L.IsGE a) ∧ ∀ b, K.IsLE b → L.IsLE b :=
  ⟨(derivedShriek h Λ).obj K, (derivedShriekPullbackAdj h Λ).unit.app K, fun n M => adj_shiftedHom_bijective (derivedShriekPullbackAdj h Λ) K M n,
    fun a _ => mapDerived_isGE3c _ K a, fun b _ => mapDerived_isLE3c _ K b⟩

section OpenImmersionCase
variable (j : U ⟶ X) [IsOpenImmersion j]

instance : (etMap j).Faithful where
  map_injective hab := e_ext (congrArg (fun c => c.left) hab)

instance : (etMap j).Full where
  map_surjective {W W'} f := ⟨etaleHomMk f.left (by
    have e : f.left ≫ eh W' ≫ j = eh W ≫ j := e_w f
    exact (cancel_mono j).1 ((Category.assoc _ _ _).trans e)), e_ext rfl⟩

instance : IsIso (etAdj j).unit := inferInstance

instance : IsIso (restrAdj j Λ).counit := by
  have : ∀ F : Sh Λ U, IsIso ((restrAdj j Λ).counit.app F) := by
    intro F
    have : IsIso ((sheafToPresheaf _ _).map ((restrAdj j Λ).counit.app F)) := by
      have : ∀ W, IsIso (((sheafToPresheaf _ _).map ((restrAdj j Λ).counit.app F)).app W) := by
        intro W
        simp [restrAdj]
        exact (F.obj.mapIso (asIso ((etAdj j).unit.app W.unop)).op).isIso_hom
      exact NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  exact NatIso.isIso_of_isIso_app _

instance : IsIso (shriekRestrictAdj j Λ).unit :=
  (Adjunction.Triple.isIso_unit_iff_isIso_counit ⟨shriekRestrictAdj j Λ, restrAdj j Λ⟩).2 inferInstance

instance : IsIso (shriekPullbackAdj j Λ).unit := by
  have : ∀ F : Sh Λ U, IsIso ((shriekPullbackAdj j Λ).unit.app F) := fun F =>
    inferInstanceAs (IsIso ((shriekRestrictAdj j Λ).unit.app F ≫ (etalePullbackIsoRestrict j Λ).inv.app ((etaleLowerShriek j Λ).obj F)))
  exact NatIso.isIso_of_isIso_app _

instance : IsIso (derivedShriekPullbackAdj j Λ).unit := dAdj3c_unit_isIso _
end OpenImmersionCase

variable {Λ} in
lemma isZero_sec_empty3c {T : SmallScheme₂} (G : Sh Λ T) (V : T.Etale) (hV : IsEmpty V.left) :
    IsZero (G.obj.obj (op V)) := by
  have hb : (⊥ : Sieve V) = Sieve.ofArrows (fun _ : PEmpty.{1} => V) (fun i => i.elim) := by
    ext Z g
    constructor
    · intro h; exact h.elim
    · rintro ⟨_, _, _, ⟨i⟩, _⟩; exact i.elim
  have H : (⊥ : Sieve V) ∈ T.smallEtaleTopology V := by
    rw [hb, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext p; exact hV.elim p
  exact (Sheaf.isTerminalOfBotCover G V H).isZero

variable {Λ} in
lemma isZero_etaleModuleSheaf_of_sections {T : SmallScheme₂} (G : Sh Λ T) (hG : ∀ V, IsZero (G.obj.obj V)) : IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  exact Sheaf.hom_ext (NatTrans.ext (funext fun V => (hG V).eq_of_src _ _))

lemma isZero_pullback_shriek_of_disjoint {T : SmallScheme₂} (f : T ⟶ X) (hf : ∀ t u, f t ≠ h u) (F : Sh Λ U) :
    IsZero ((etaleLowerShriek h Λ ⋙ pb Λ f).obj F) := by
  refine isZero_leftAdjoint_obj_of_isZero ((shriekRestrictAdj h Λ).comp (etalePullbackPushAdj Λ f)) F (isZero_etaleModuleSheaf_of_sections _ fun W => ?_)
  refine isZero_sec_empty3c _ ((bcE f).obj ((etMap h).obj W.unop)) ⟨fun p => ?_⟩
  have w : etaleBaseChangeFst f ((etMap h).obj W.unop) ≫ (eh W.unop ≫ h) = eh ((bcE f).obj ((etMap h).obj W.unop)) ≫ f :=
    (etaleBaseChange_isPullback f ((etMap h).obj W.unop)).w
  have w' := congrArg (fun a => a p) w
  simp only [Scheme.Hom.comp_apply] at w'
  exact hf _ _ w'.symm

lemma isZero_derivedEtalePullback_derivedShriek {T : SmallScheme₂} (f : T ⟶ X) (hf : ∀ t u, f t ≠ h u) (K : D Λ U) :
    IsZero ((derivedEtalePullback Λ f).obj ((derivedShriek h Λ).obj K)) :=
  (isZero_mapDerived3c (etaleLowerShriek h Λ ⋙ pb Λ f) (isZero_pullback_shriek_of_disjoint h Λ f hf) K).of_iso
    ((dComp (etaleLowerShriek h Λ) (pb Λ f)).app K)

lemma vanOn_derivedShriek (K : D Λ U) : VanOn ((derivedShriek h Λ).obj K) (Set.range h)ᶜ := fun x hx =>
  isZero_derivedEtalePullback_derivedShriek h Λ x.x (fun t u e => hx ⟨u, by
    have : t = IsLocalRing.closedPoint x.Ω := Subsingleton.elim (α := PrimeSpectrum x.Ω) _ _
    rw [← e, this]; rfl⟩) K
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem exists_isEtaleShriek_of_etale (h : X ⟶ Y) [Etale h] (K : D Λ X) : ∃ (L : D Λ Y) (η : K ⟶ (derivedEtalePullback Λ h).obj L), IsEtaleShriek η ∧
    (∀ a, K.IsGE a → L.IsGE a) ∧ ∀ b, K.IsLE b → L.IsLE b := exists_isEtaleShriek_isGE_isLE h Λ K
theorem exists_isEtaleShriek_of_isOpenImmersion (j : X ⟶ Y) [IsOpenImmersion j] (K : D Λ X) : ∃ (L : D Λ Y) (η : K ⟶ (derivedEtalePullback Λ j).obj L),
    IsEtaleShriek η ∧ IsIso η ∧ VanOn L (Set.range j)ᶜ ∧ (∀ a, K.IsGE a → L.IsGE a) ∧ ∀ b, K.IsLE b → L.IsLE b :=
  ⟨(derivedShriek j Λ).obj K, (derivedShriekPullbackAdj j Λ).unit.app K, fun n M => adj_shiftedHom_bijective (derivedShriekPullbackAdj j Λ) K M n,
    inferInstance, vanOn_derivedShriek j Λ K, fun a _ => mapDerived_isGE3c _ K a, fun b _ => mapDerived_isLE3c _ K b⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem subsingleton_HP_of_injective (G : Sh Λ X) [Injective G] (U : X.Etale) (n : ℤ) (hn : 0 < n) :
    Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj G) (eh U) n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  obtain ⟨L, η, hη, hge, hle⟩ := exists_isEtaleShriek_of_etale (eh U) (done Λ U.left)
  have : L.IsGE 0 := hge 0 inferInstance
  have : L.IsLE 0 := hle 0 inferInstance
  obtain ⟨H, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE L 0
  have : Subsingleton (Abelian.Ext.{0} H G (m + 1)) := Abelian.Ext.subsingleton_of_injective H G m
  have h1 : Subsingleton (ShiftedHom ((singleTerm₂ Λ X).obj H) ((singleTerm₂ Λ X).obj G) ((m + 1 : ℕ) : ℤ)) :=
    Equiv.subsingleton (Abelian.Ext.homEquiv (X := H) (Y := G) (n := m + 1)).symm
  have h2 : Subsingleton (ShiftedHom L ((singleTerm₂ Λ X).obj G) ((m + 1 : ℕ) : ℤ)) := ⟨fun a b => by
    have := Subsingleton.elim (α := ShiftedHom ((singleTerm₂ Λ X).obj H) ((singleTerm₂ Λ X).obj G) ((m + 1 : ℕ) : ℤ))
      (e.inv ≫ a) (e.inv ≫ b)
    exact (cancel_epi e.inv).1 this⟩
  have h3 : Subsingleton (ShiftedHom (done Λ U.left) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj G)) ((m + 1 : ℕ) : ℤ)) :=
    ⟨fun a b => by
      obtain ⟨a', rfl⟩ := (hη _ _).2 a
      obtain ⟨b', rfl⟩ := (hη _ _).2 b
      rw [Subsingleton.elim a' b']⟩
  exact ⟨fun a b => by
    have := Subsingleton.elim (α := ShiftedHom (done Λ U.left) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj G)) ((m + 1 : ℕ) : ℤ))
      (((derivedPullbackIdIso Λ U.left).app (done Λ U.left)).inv ≫ a.hom) (((derivedPullbackIdIso Λ U.left).app (done Λ U.left)).inv ≫ b.hom)
    exact (cancel_epi _).1 this⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
set_option backward.isDefEq.respectTransparency false
section
variable {A A' B B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {P : A ⥤ B} {P' : A' ⥤ B'} {G R : A ⥤ A'} {G' R' : B ⥤ B'} {p : B ⥤ A} {p' : B' ⥤ A'} {g : A' ⥤ A} {g' : B' ⥤ B}
theorem mate_isIso3f (a : P ⊣ p) (a' : P' ⊣ p') (b : G ⊣ g) (b' : G' ⊣ g') (r : R ⊣ g) (r' : R' ⊣ g')
    (α : G ⋙ P' ⟶ P ⋙ G') (F : B)
    (h : IsIso (R.map (p.map (r'.unit.app F) ≫ (conjugateEquiv (a.comp b') (b.comp a') α).app (R'.obj F)) ≫
      r.counit.app (p'.obj (R'.obj F)))) :
    IsIso (a'.homEquiv _ _ (α.app (p.obj F) ≫ G'.map (a.counit.app F))) := by
  set γ := conjugateEquiv (a.comp b') (b.comp a') α
  set β := a'.homEquiv _ _ (α.app (p.obj F) ≫ G'.map (a.counit.app F))
  have u := unit_conjugateEquiv (a.comp b') (b.comp a') α (p.obj F)
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at u
  have s1 : b.unit.app (p.obj F) ≫ g.map β = p.map (b'.unit.app F) ≫ γ.app (G'.obj F) := by
    have n := γ.naturality (G'.map (a.counit.app F))
    have n2 := b'.unit.naturality (a.counit.app F)
    simp only [Functor.comp_map, Functor.id_map, Category.assoc] at n u n2
    simp only [β, Adjunction.homEquiv_unit, Functor.map_comp]
    rw [← reassoc_of% u]
    erw [← n]
    rw [← p.map_comp_assoc]
    erw [← n2]
    rw [p.map_comp_assoc]
    erw [a.right_triangle_components_assoc]
    rfl
  have s2 : β ≫ p'.map ((b'.leftAdjointUniq r').hom.app F) = (b.leftAdjointUniq r).hom.app (p.obj F) ≫
      R.map (p.map (r'.unit.app F) ≫ γ.app (R'.obj F)) ≫ r.counit.app (p'.obj (R'.obj F)) := by
    apply (b.homEquiv _ _).injective
    have n := γ.naturality ((b'.leftAdjointUniq r').hom.app F)
    simp only [Functor.comp_map] at n
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, g.map_comp, reassoc_of% s1, ← n, ← p.map_comp_assoc,
      Adjunction.unit_leftAdjointUniq_hom_app, g.map_comp,
      reassoc_of% (Adjunction.unit_leftAdjointUniq_hom_app b r), ← Adjunction.homEquiv_unit]
    exact ((r.homEquiv _ _).apply_symm_apply _).symm.trans (congrArg _ (r.homEquiv_counit _ _ _))
  have : IsIso (β ≫ p'.map ((b'.leftAdjointUniq r').hom.app F)) := by rw [s2]; infer_instance
  exact IsIso.of_isIso_comp_right β (p'.map ((b'.leftAdjointUniq r').hom.app F))
end
variable {X X' S S' : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} [Etale g] [Etale g']
def etaleBaseChangeComparison (sq : IsPullback g' p' p g) (W : S'.Etale) :
    (etMap g').obj ((bcE p').obj W) ⟶ (bcE p).obj ((etMap g).obj W) :=
  (etMap g').map ((bcE p').map ((etAdj g).unit.app W) ≫ (etaleBaseChangeCompIso p' g (g' ≫ p) sq.w.symm).hom.app _ ≫
    (etaleBaseChangeCompIso g' p (g' ≫ p) rfl).inv.app _) ≫ (etAdj g').counit.app _
theorem isIso_etaleBaseChangeComparison (sq : IsPullback g' p' p g) (W : S'.Etale) : IsIso (etaleBaseChangeComparison sq W) := by
  have h1 : (etaleBaseChangeComparison sq W).left ≫ etaleBaseChangeFst p _ = etaleBaseChangeFst p' W := by
    have e1 : ((etAdj g').counit.app ((bcE p).obj ((etMap g).obj W))).left = etaleBaseChangeFst g' _ := Category.id_comp _
    have e2 : ((etAdj g).unit.app W).left ≫ etaleBaseChangeFst g ((etMap g).obj W) = 𝟙 W.left :=
      (etaleBaseChange_isPullback g _).lift_fst _ _ _
    show ((((bcE p').map ((etAdj g).unit.app W)).left ≫ ((etaleBaseChangeCompIso p' g (g' ≫ p) sq.w.symm).hom.app _).left ≫
      ((etaleBaseChangeCompIso g' p (g' ≫ p) rfl).inv.app _).left) ≫ ((etAdj g').counit.app _).left) ≫ _ = _
    rw [e1]
    simp only [Category.assoc]
    rw [etaleBaseChangeCompIso_inv_fst, etaleBaseChangeCompIso_hom_fst]
    erw [etaleBaseChange_map_fst_assoc, e2]
    exact Category.comp_id _
  have h2 : (etaleBaseChangeComparison sq W).left ≫ eh _ = eh ((bcE p').obj W) ≫ g' := e_w _
  have P1 : IsPullback (etaleBaseChangeFst p' W) (eh ((bcE p').obj W) ≫ g') (eh W ≫ g) p :=
    (etaleBaseChange_isPullback p' W).paste_vert sq.flip
  have P2 := etaleBaseChange_isPullback p ((etMap g).obj W)
  have h3 : (etaleBaseChangeComparison sq W).left = (P1.isoIsPullback _ _ P2).hom :=
    P2.hom_ext (h1.trans (P1.isoIsPullback_hom_fst _ _ P2).symm) (h2.trans (P1.isoIsPullback_hom_snd _ _ P2).symm)
  have h4 : IsIso ((Scheme.Etale.forget X ⋙ Over.forget X).map (etaleBaseChangeComparison sq W)) := by
    show IsIso (etaleBaseChangeComparison sq W).left
    rw [h3]; infer_instance
  exact isIso_of_reflects_iso _ (Scheme.Etale.forget X ⋙ Over.forget X)
variable (Λ : Type) [CommRing Λ]
lemma conjugateEquiv_pbComp_inv {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    conjugateEquiv ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ f)) (etalePullbackPushAdj Λ fg) (pbComp Λ f g fg h).inv =
      (pushComp Λ f g fg h).hom :=
  congrArg Iso.inv ((conjugateIsoEquiv _ _).apply_symm_apply _)
theorem adjunctionBaseChangeMap_isIso (sq : IsPullback g' p' p g) (F : Sh Λ X) :
    IsIso (adjunctionBaseChangeMap (etalePullbackPushAdj Λ p) (etalePullbackPushAdj Λ p') (pbComp Λ p' g (g' ≫ p) sq.w.symm) (pbComp Λ g' p (g' ≫ p) rfl) F) := by
  have H := mate_isIso3f (etalePullbackPushAdj Λ p) (etalePullbackPushAdj Λ p') (etalePullbackPushAdj Λ g) (etalePullbackPushAdj Λ g') (restrAdj g Λ) (restrAdj g' Λ)
    ((pbComp Λ p' g (g' ≫ p) sq.w.symm).hom ≫ (pbComp Λ g' p (g' ≫ p) rfl).inv) F (by
      rw [← conjugateEquiv_comp _ (etalePullbackPushAdj Λ (g' ≫ p)), conj_pbComp, conjugateEquiv_pbComp_inv]
      refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf _ _) ?_ _
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun W => ?_)
      have := isIso_etaleBaseChangeComparison sq W.unop
      have k : IsIso (F.obj.map (etaleBaseChangeComparison sq W.unop).op) := inferInstance
      rw [etaleBaseChangeComparison] at k
      simp only [op_comp, Functor.map_comp] at k
      show IsIso ((F.obj.map ((etAdj g').counit.app ((bcE p).obj ((etMap g).obj W.unop))).op ≫
        F.obj.map ((etMap g').map ((etaleBaseChangeCompIso g' p (g' ≫ p) rfl).inv.app ((etMap g).obj W.unop))).op ≫
        F.obj.map ((etMap g').map ((etaleBaseChangeCompIso p' g (g' ≫ p) sq.w.symm).hom.app ((etMap g).obj W.unop))).op) ≫
        F.obj.map ((etMap g').map ((bcE p').map ((etAdj g).unit.app W.unop))).op)
      simpa only [Category.assoc] using k)
  rw [NatTrans.comp_app, Category.assoc] at H
  exact H
theorem injective_pullback_obj (I : Sh Λ X) (hI : Injective I) : Injective ((pb Λ g').obj I) :=
  Injective.of_iso ((etalePullbackIsoRestrict g' Λ).app I).symm ((shriekRestrictAdj g' Λ).map_injective I hI)
end EtaleCohomologyTheory
end
end
