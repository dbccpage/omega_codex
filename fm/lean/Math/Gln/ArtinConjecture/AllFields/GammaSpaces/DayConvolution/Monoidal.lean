import Gln.ArtinConjecture.AllFields.GammaSpaces.DayConvolution.Linearization
open CategoryTheory MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open FinPt

namespace DayConvolution₂
variable (X Y Z W : GammaSet₂)

theorem comp_app {X Y Z : GammaSet₂} (f : X ⟶ Y) (g : Y ⟶ Z) (K x) : (f ≫ g).app K x = g.app K (f.app K x) := rfl
theorem id_app (K x) : NatTrans.app (𝟙 X) K x = x := rfl

macro "day_simp" : tactic => `(tactic| simp only [comp_app, id_app, app_map, map_pair, swap_pair, assoc_pair, unit_pair, pair_left, pair_right, map_map])

@[reassoc (attr := simp)] theorem swap_swap : swap X Y ≫ swap Y X = 𝟙 _ := ext₂ fun _ _ => by day_simp; exact map_eq_self _ rfl

def swapIso : day X Y ≅ day Y X := ⟨swap X Y, swap Y X, swap_swap .., swap_swap ..⟩

def assocIso : day (day X Y) Z ≅ day X (day Y Z) where
  hom := assoc X Y Z
  inv := swap _ _ ≫ assoc _ _ _ ≫ swap _ _ ≫ assoc _ _ _ ≫ swap _ _
  hom_inv_id := ext₃ fun _ _ _ => by day_simp; exact map_eq_self _ rfl
  inv_hom_id := ext₃' fun _ _ _ => by day_simp; exact map_eq_self _ rfl

theorem exists_pt {K} (i : GammaSet₂.unit.obj K) : ∃ u, GammaSet₂.unit.map u pt = i := ⟨hom fun _ => i, rfl⟩

def snd (K : FinPt) : smash one K ⟶ K := hom fun x => some x.2

def unitInv : X ⟶ day GammaSet₂.unit X where
  app K := ↾fun x => (day _ _).map (snd K) (pair pt x)
  naturality K L f := ConcreteCategory.hom_ext _ _ fun x => by
    change (day _ _).map (snd L) (pair pt (X.map f x)) = (day _ _).map f ((day _ _).map (snd K) (pair pt x))
    day_simp
    congr 3
    exact hom_ext fun k => by cases h : f.fn k.2 <;> simp [snd, smashMap, h]

theorem unitInv_app (K x) : (unitInv X).app K x = (day _ _).map (snd K) (pair pt x) := rfl

def unitIso : day GammaSet₂.unit X ≅ X where
  hom := unit X
  inv := unitInv X
  hom_inv_id := ext₂ fun i _ => by obtain ⟨u, rfl⟩ := exists_pt i; day_simp; rw [unitInv_app, map_map]; rfl
  inv_hom_id := GammaSet₂.hom_ext fun _ _ => by rw [comp_app, unitInv_app]; day_simp; exact map_eq_self _ rfl

theorem pentagon : map (assoc X Y Z) (𝟙 W) ≫ assoc _ _ _ ≫ map (𝟙 _) (assoc _ _ _) = assoc _ _ _ ≫ assoc _ _ _ :=
  ext₃ fun w _ _ => by
    obtain ⟨a, b, x, y, u, rfl⟩ := exists_pair w
    simp only [pair_left, app_map]
    congr 1
    day_simp; rfl

theorem triangle : assoc X _ Y ≫ map (𝟙 _) (unit Y) = map (swap _ _ ≫ unit X) (𝟙 Y) := ext₃ fun _ i _ => by
  obtain ⟨u, rfl⟩ := exists_pt i
  simp only [pair_left, pair_right, app_map]
  congr 1
  day_simp; rfl

theorem hexagon : assoc X Y Z ≫ swap _ _ ≫ assoc _ _ _ = map (swap _ _) (𝟙 _) ≫ assoc _ _ _ ≫ map (𝟙 _) (swap _ _) :=
  ext₃ fun _ _ _ => by day_simp; rfl

theorem hexagon' : (assocIso X Y Z).inv ≫ swap _ _ ≫ (assocIso _ _ _).inv = map (𝟙 _) (swap _ _) ≫ (assocIso _ _ _).inv ≫ map (swap _ _) (𝟙 _) :=
  ext₃' fun _ _ _ => by simp only [assocIso]; day_simp; rfl

theorem flat_unit : GammaSet₂.Flat GammaSet₂.unit :=
  .of_elements (fun x y _ => ⟨one, pt, hom fun _ => x, hom fun _ => y, rfl, rfl⟩) fun _ _ x e => ⟨one, pt, hom fun _ => x, rfl, hom_ext fun _ => e⟩
end DayConvolution₂

structure FlatGammaSet : Type 1 where
  X : GammaSet₂
  flat : GammaSet₂.Flat X

namespace FlatGammaSet
open DayConvolution₂

@[ext] structure Hom (A B : FlatGammaSet) : Type 1 where
  f : A.X ⟶ B.X

instance instCategory : Category FlatGammaSet where
  Hom := Hom
  id _ := ⟨𝟙 _⟩
  comp f g := ⟨f.f ≫ g.f⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev ι : FlatGammaSet ⥤ GammaSet₂ where
  obj := X
  map f := f.f
  map_id _ := rfl
  map_comp _ _ := rfl

def iso {A B : FlatGammaSet} (e : A.X ≅ B.X) : A ≅ B := ⟨⟨e.hom⟩, ⟨e.inv⟩, Hom.ext e.hom_inv_id, Hom.ext e.inv_hom_id⟩

instance : MonoidalCategoryStruct FlatGammaSet where
  tensorObj A B := ⟨day A.X B.X, A.flat.day B.flat⟩
  whiskerLeft _ _ _ g := ⟨map (𝟙 _) g.f⟩
  whiskerRight f _ := ⟨map f.f (𝟙 _)⟩
  tensorHom f g := ⟨map f.f g.f⟩
  tensorUnit := ⟨GammaSet₂.unit, flat_unit⟩
  associator _ _ _ := iso (assocIso ..)
  leftUnitor _ := iso (unitIso _)
  rightUnitor _ := iso (swapIso _ _ ≪≫ unitIso _)

instance : MonoidalCategory FlatGammaSet := .ofTensorHom (fun _ _ => Hom.ext map_id) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  (fun _ _ _ _ => Hom.ext (map_comp ..)) (fun _ _ _ => Hom.ext (assoc_nat ..)) (fun _ => Hom.ext (unit_nat _))
  (fun f => Hom.ext ((swap_nat_assoc f.f (𝟙 _) _).trans (swap _ _ ≫= unit_nat f.f))) (fun _ _ _ _ => Hom.ext (DayConvolution₂.pentagon ..))
  fun _ _ => Hom.ext (DayConvolution₂.triangle ..)

instance : SymmetricCategory FlatGammaSet where
  braiding _ _ := iso (swapIso ..)
  braiding_naturality_right _ _ _ _ := Hom.ext (swap_nat ..)
  braiding_naturality_left _ _ := Hom.ext (swap_nat ..)
  hexagon_forward _ _ _ := Hom.ext (hexagon ..)
  hexagon_reverse _ _ _ := Hom.ext (hexagon' ..)
  symmetry _ _ := Hom.ext (swap_swap ..)

end FlatGammaSet

abbrev FlatGammaDiagram (I : Type) [SmallCategory I] : Type 1 := I ⥤ SimplexCategoryᵒᵖ ⥤ FlatGammaSet

namespace FlatGammaDiagram
variable {I : Type} [SmallCategory I]

abbrev ι : FlatGammaDiagram I ⥤ I ⥤ GSp := each I (each SimplexCategoryᵒᵖ FlatGammaSet.ι)

theorem flat (A : FlatGammaDiagram I) (i) : GSp.Flat ((ι.obj A).obj i) := fun n => ((A.obj i).obj n).flat

theorem hom_ext {A B : FlatGammaDiagram I} {f g : A ⟶ B} (h : ∀ i n, ((f.app i).app n).f = ((g.app i).app n).f) : f = g :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun n => FlatGammaSet.Hom.ext (h i n)))

def of (A : I ⥤ GSp) (h : ∀ i, GSp.Flat (A.obj i)) : FlatGammaDiagram I where
  obj i :=
    { obj n := ⟨(A.obj i).obj n, h i n⟩
      map θ := ⟨(A.obj i).map θ⟩
      map_id _ := FlatGammaSet.Hom.ext ((A.obj i).map_id _)
      map_comp _ _ := FlatGammaSet.Hom.ext ((A.obj i).map_comp ..) }
  map φ := ⟨fun n => ⟨(A.map φ).app n⟩, fun _ _ θ => FlatGammaSet.Hom.ext ((A.map φ).naturality θ)⟩
  map_id i := NatTrans.ext (funext fun n => FlatGammaSet.Hom.ext (congr_app (A.map_id i) n))
  map_comp φ ψ := NatTrans.ext (funext fun n => FlatGammaSet.Hom.ext (congr_app (A.map_comp φ ψ) n))

def hom {A B : FlatGammaDiagram I} (f : ι.obj A ⟶ ι.obj B) : A ⟶ B where
  app i := ⟨fun n => ⟨(f.app i).app n⟩, fun _ _ θ => FlatGammaSet.Hom.ext ((f.app i).naturality θ)⟩
  naturality _ _ φ := NatTrans.ext (funext fun n => FlatGammaSet.Hom.ext (congr_app (f.naturality φ) n))

example (A : I ⥤ GSp) (h) : ι.obj (of A h) = A := rfl
example : SymmetricCategory (FlatGammaDiagram I) := inferInstance

end FlatGammaDiagram
end ArtinAllFields.GammaSpaceModel
