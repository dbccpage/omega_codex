import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
section abs
variable {C : Type*} [Category* C] {ι : Type*} {D : ι → Type*} [∀ i, Category* (D i)]
  (L : ∀ i, C ⥤ D i) (R : ∀ i, D i ⥤ C) (adj : ∀ i, L i ⊣ R i) [HasProductsOfShape ι C]
def godementFunctor : C ⥤ C where
  obj F := ∏ᶜ fun i => (R i).obj ((L i).obj F)
  map a := Limits.Pi.map fun i => (R i).map ((L i).map a)
  map_id F := by ext i; simp
  map_comp a b := by ext i; simp
def godementProj (F : C) (i) : (godementFunctor L R).obj F ⟶ (R i).obj ((L i).obj F) := Pi.π _ i
theorem godementFunctor_hom_ext {Z F : C} {a b : Z ⟶ (godementFunctor L R).obj F} (h : ∀ i, a ≫ godementProj L R F i = b ≫ godementProj L R F i) : a = b :=
  Pi.hom_ext _ _ h
set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem godementFunctor_map_π {F G : C} (a : F ⟶ G) (i) :
    (godementFunctor L R).map a ≫ godementProj L R G i = godementProj L R F i ≫ (R i).map ((L i).map a) :=
  Limits.Pi.map_π (fun i => (R i).map ((L i).map a)) i
def godementLift {Z F : C} (f : ∀ i, Z ⟶ (R i).obj ((L i).obj F)) : Z ⟶ (godementFunctor L R).obj F := Pi.lift f
set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem godementLift_π {Z F : C} (f : ∀ i, Z ⟶ (R i).obj ((L i).obj F)) (i) :
    godementLift L R f ≫ godementProj L R F i = f i := CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π f i
def godementIsLimit (F : C) : IsLimit (Fan.mk ((godementFunctor L R).obj F) (godementProj L R F)) :=
  productIsProduct fun i => (R i).obj ((L i).obj F)
def godementUnit : 𝟭 C ⟶ godementFunctor L R where
  app F := godementLift L R fun i => (adj i).unit.app F
  naturality F G a := by
    refine godementFunctor_hom_ext L R fun i => ?_
    rw [Category.assoc, Category.assoc, godementLift_π, godementFunctor_map_π, godementLift_π_assoc]
    exact (adj i).unit.naturality a
@[reassoc] theorem godementUnit_π (F : C) (i) : (godementUnit L R adj).app F ≫ godementProj L R F i = (adj i).unit.app F :=
  godementLift_π _ _ _ _
theorem godementUnit_map_mono (F : C) (i) : Mono ((L i).map ((godementUnit L R adj).app F)) := by
  have h : (L i).map ((godementUnit L R adj).app F) ≫ (L i).map (godementProj L R F i) ≫ (adj i).counit.app ((L i).obj F) = 𝟙 _ := by
    rw [← (L i).map_comp_assoc, godementUnit_π]
    exact (adj i).left_triangle_components F
  exact mono_of_mono_fac h
end abs
variable {Λ : Type} [CommRing Λ]
def godementGeomPoint (X : SmallScheme₂) (x : X) : GPt X := (exists_small x).choose
lemma godementGeomPoint_pt (X : SmallScheme₂) (x : X) : (godementGeomPoint X x).pt = x := (exists_small x).choose_spec.1
abbrev godementSitePoint (X : SmallScheme₂) (x : X) := Scheme.pointSmallEtale (godementGeomPoint X x).x
theorem godementSitePoint_cons (X : SmallScheme₂) : (ObjectProperty.ofObj (godementSitePoint X)).IsConservativeFamilyOfPoints :=
  Scheme.isConservative_pointSmallEtale _ (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, _, godementGeomPoint_pt X x⟩)
instance godement_etaleSheaf_hasProducts (Λ : Type) [CommRing Λ] (X : SmallScheme₂) : HasProducts.{0} (Sh Λ X) := by
  have : HasLimitsOfSize.{0, 0} (Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) := inferInstance
  exact fun _ => HasLimitsOfSize.has_limits_of_shape _
variable (Λ) in
abbrev godementStalk (X : SmallScheme₂) (x : X) : Sh Λ X ⥤ ModuleCat.{0} Λ := (godementSitePoint X x).sheafFiber
variable (Λ) in
abbrev godementSkyscraper (X : SmallScheme₂) (x : X) : ModuleCat.{0} Λ ⥤ Sh Λ X := (godementSitePoint X x).skyscraperSheafFunctor
theorem cechEx_godementFunctor (X : SmallScheme₂) (F : Sh Λ X) {V U : X.Etale} (a : V ⟶ U) [Surjective a.left] :
    CechEx ((godementFunctor (godementStalk Λ X) (godementSkyscraper Λ X)).obj F).obj a := by
  have hl : IsLimit (Fan.mk ((sheafToPresheaf _ _).obj ((godementFunctor (godementStalk Λ X) (godementSkyscraper Λ X)).obj F))
      fun x => (sheafToPresheaf _ _).map (godementProj (godementStalk Λ X) (godementSkyscraper Λ X) F x)) :=
    isLimitMapConeFanMkEquiv (sheafToPresheaf _ _) _ _ (isLimitOfPreserves (sheafToPresheaf _ _) (godementIsLimit _ _ F))
  exact cechEx_prod_skyscraper (godementGeomPoint X) (fun x => (godementStalk Λ X x).obj F) _ _ ⟨hl⟩ a
theorem exists_godement_embedding (Λ : Type) [CommRing Λ] (X : SmallScheme₂) : ∃ (T : Sh Λ X ⥤ Sh Λ X) (η : 𝟭 _ ⟶ T),
    (∀ F, Mono (η.app F)) ∧ ∀ F, IsCechExactQuasiCompactSep (T.obj F) := by
  refine ⟨godementFunctor (godementStalk Λ X) (godementSkyscraper Λ X), godementUnit (godementStalk Λ X) (godementSkyscraper Λ X) fun x => (godementSitePoint X x).skyscraperSheafAdjunction, fun F => ?_, fun F V U a _ _ ha => ?_⟩
  · have hP := (godementSitePoint_cons X).jointlyReflectMonomorphisms (A := ModuleCat.{0} Λ)
    refine (hP.mono_iff _).2 ?_
    rintro ⟨_, ⟨x⟩⟩
    exact godementUnit_map_mono (godementStalk Λ X) (godementSkyscraper Λ X) _ F x
  · have : Surjective a.left := ha
    exact cechEx_godementFunctor X F a
end EtaleCohomologyTheory
