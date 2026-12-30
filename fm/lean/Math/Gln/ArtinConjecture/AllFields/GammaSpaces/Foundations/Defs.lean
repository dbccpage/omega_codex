import Mathlib
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

structure FinPt : Type 1 where
  of ::
  carrier : Type
  [finite : Finite carrier]
attribute [instance] FinPt.finite
instance : CoeSort FinPt Type := ⟨FinPt.carrier⟩

namespace FinPt
@[ext] structure Hom (K L : FinPt) : Type where
  fn : K → Option L

instance instCategory : Category.{0} FinPt where
  Hom := Hom
  id _ := ⟨some⟩
  comp f g := ⟨fun k => (f.fn k).bind g.fn⟩
  id_comp _ := rfl
  comp_id f := Hom.ext (funext fun k => by simp)
  assoc f g h := Hom.ext (funext fun k => Option.bind_assoc _ _ _)

@[ext] lemma hom_ext {K L : FinPt} {f g : K ⟶ L} (h : ∀ k, f.fn k = g.fn k) : f = g := Hom.ext (funext h)
@[simp] lemma id_fn (K : FinPt) (k : K) : Hom.fn (𝟙 K) k = some k := rfl
@[simp] lemma comp_fn {K L M : FinPt} (f : K ⟶ L) (g : L ⟶ M) (k : K) : (f ≫ g).fn k = (f.fn k).bind g.fn := rfl

def hom {K L : FinPt} (f : K → Option L) : K ⟶ L := ⟨f⟩
@[simp] lemma hom_fn {K L : FinPt} (f : K → Option L) : (hom f).fn = f := rfl

abbrev nil : FinPt := of Empty
abbrev one : FinPt := of Unit
abbrev wedge (K L : FinPt) : FinPt := of (K ⊕ L)
abbrev smash (K L : FinPt) : FinPt := of (K × L)
def null (K L : FinPt) : K ⟶ L := hom fun _ => none
def prl (K L : FinPt) : wedge K L ⟶ K := hom Sum.getLeft?
def prr (K L : FinPt) : wedge K L ⟶ L := hom Sum.getRight?
open scoped Classical in
def ind {K : FinPt} (s : Set K) : K ⟶ one := hom fun k => if k ∈ s then some () else none
def smashMap {K K' L L' : FinPt} (f : K ⟶ K') (g : L ⟶ L') : smash K L ⟶ smash K' L' :=
  hom fun x => (f.fn x.1).bind fun a => (g.fn x.2).map fun b => (a, b)
@[simp] lemma smashMap_id (K L : FinPt) : smashMap (𝟙 K) (𝟙 L) = 𝟙 _ := rfl
lemma smashMap_comp {K K' K'' L L' L'' : FinPt} (f : K ⟶ K') (f' : K' ⟶ K'') (g : L ⟶ L') (g' : L' ⟶ L'') :
    smashMap (f ≫ f') (g ≫ g') = smashMap f g ≫ smashMap f' g' := by
  refine hom_ext fun x => ?_
  simp only [smashMap, hom_fn, comp_fn]
  cases f.fn x.1 <;> cases g.fn x.2 <;> simp
end FinPt

abbrev Gam : Type := InducedCategory FinPt fun n : ℕ => FinPt.of (Fin n)
abbrev Gam.ι : Gam ⥤ FinPt := inducedFunctor _

abbrev GammaSet₂ : Type 1 := FinPt ⥤ Type
abbrev GSp : Type 1 := SimplicialObject GammaSet₂

section lin
variable (R : Type) [CommRing R]
def linRel (X : GammaSet₂) : Submodule R (X.obj .one →₀ R) :=
  .span R (Set.range fun x : X.obj (.of Bool) => Finsupp.single (X.map (FinPt.ind .univ) x) 1
    - Finsupp.single (X.map (FinPt.ind (K := .of Bool) {true}) x) 1 - Finsupp.single (X.map (FinPt.ind (K := .of Bool) {false}) x) 1)

lemma linRel_le {X Y : GammaSet₂} (f : X ⟶ Y) : linRel R X ≤ (linRel R Y).comap (Finsupp.lmapDomain R R (f.app .one)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, rfl⟩
  refine Submodule.subset_span ⟨f.app _ x, ?_⟩
  simp only [map_sub]
  simp

def lin : GammaSet₂ ⥤ ModuleCat.{0} R where
  obj X := .of R ((X.obj .one →₀ R) ⧸ linRel R X)
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ _ (linRel_le R f))
  map_id X := by ext; simp
  map_comp f g := by ext; simp

def linMk {X : GammaSet₂} (x : X.obj .one) : (lin R).obj X := Submodule.Quotient.mk (Finsupp.single x 1)

abbrev underivedChains : GSp ⥤ SimplicialObject (ModuleCat.{0} R) := (Functor.whiskeringRight _ _ _).obj (lin R)
end lin

def GammaSet₂.Flat (X : GammaSet₂) : Prop := PreservesLimitsOfShape WalkingCospan X
def GSp.Flat (X : GSp) : Prop := ∀ n, GammaSet₂.Flat (X.obj n)

abbrev Bar (X : GammaSet₂) (n : ℕ) (K : FinPt) : Type :=
  Σ σ : Fin (n + 1) ⥤ Gam, X.obj (Gam.ι.obj (σ.obj 0)) × (Gam.ι.obj (σ.obj (Fin.last n)) ⟶ K)

lemma Bar.ext {X : GammaSet₂} {n : ℕ} {K : FinPt} {σ : Fin (n + 1) ⥤ Gam} {x y : X.obj (Gam.ι.obj (σ.obj 0))}
    {f g : Gam.ι.obj (σ.obj (Fin.last n)) ⟶ K} (h : x = y) (h' : f = g) : (⟨σ, x, f⟩ : Bar X n K) = ⟨σ, y, g⟩ := by
  rw [h, h']

def barObj (X : GammaSet₂) (n : SimplexCategoryᵒᵖ) : GammaSet₂ where
  obj K := Bar X n.unop.len K
  map f := ↾fun x => ⟨x.1, x.2.1, x.2.2 ≫ f⟩
  map_id K := ConcreteCategory.hom_ext _ _ fun x => (Bar.ext rfl (Category.comp_id _))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    (Bar.ext rfl (Category.assoc _ _ _).symm)

def barMap (X : GammaSet₂) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) : barObj X n ⟶ barObj X m where
  app K := ↾fun x => ⟨θ.unop.toOrderHom.monotone.functor ⋙ x.1,
    (x.1 ⋙ Gam.ι ⋙ X).map (homOfLE (Fin.zero_le _)) x.2.1, (x.1 ⋙ Gam.ι).map (homOfLE (Fin.le_last _)) ≫ x.2.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    (Bar.ext rfl (Category.assoc _ _ _).symm)

lemma GammaSet₂.hom_ext {X Y : GammaSet₂} {f g : X ⟶ Y} (h : ∀ K x, f.app K x = g.app K x) : f = g :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ (h K))
lemma GSp.hom_ext {X Y : GSp} {f g : X ⟶ Y} (h : ∀ n K x, (f.app n).app K x = (g.app n).app K x) : f = g :=
  NatTrans.ext (funext fun n => GammaSet₂.hom_ext (h n))

def bar : GammaSet₂ ⥤ GSp where
  obj X :=
    { obj := barObj X
      map := barMap X
      map_id n := GammaSet₂.hom_ext fun K x => (Bar.ext
        (ConcreteCategory.congr_hom ((x.1 ⋙ Gam.ι ⋙ X).map_id 0) x.2.1)
        (congrArg (· ≫ x.2.2) ((x.1 ⋙ Gam.ι).map_id _)))
      map_comp θ η := GammaSet₂.hom_ext fun K x => (Bar.ext
        (ConcreteCategory.congr_hom ((x.1 ⋙ Gam.ι ⋙ X).map_comp (homOfLE (Fin.zero_le _))
          (θ.unop.toOrderHom.monotone.functor.map (homOfLE (Fin.zero_le (η.unop.toOrderHom 0))))) x.2.1)
        ((congrArg (· ≫ x.2.2) ((x.1 ⋙ Gam.ι).map_comp
          (θ.unop.toOrderHom.monotone.functor.map (homOfLE (Fin.le_last (η.unop.toOrderHom (Fin.last _)))))
          (homOfLE (Fin.le_last _)))).trans (Category.assoc _ _ _))) }
  map f :=
    { app n := { app K := ↾fun x => ⟨x.1, f.app _ x.2.1, x.2.2⟩, naturality _ _ _ := rfl }
      naturality _ _ _ := GammaSet₂.hom_ext fun K x => (Bar.ext
        (ConcreteCategory.congr_hom (f.naturality _) x.2.1) rfl) }
  map_id _ := rfl
  map_comp _ _ := rfl

def diagonal (C : Type*) [Category* C] : SimplicialObject (SimplicialObject C) ⥤ SimplicialObject C :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

abbrev disc : GammaSet₂ ⥤ GSp := Functor.const _

def flatResolution : GSp ⥤ GSp := (Functor.whiskeringRight _ _ _).obj bar ⋙ diagonal _

def barEval (X : GammaSet₂) (n : SimplexCategoryᵒᵖ) : barObj X n ⟶ X where
  app K := ↾fun x => X.map x.2.2 ((x.1 ⋙ Gam.ι ⋙ X).map (homOfLE (Fin.zero_le _)) x.2.1)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom (X.map_comp x.2.2 f) _

lemma barMap_eval (X : GammaSet₂) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) : barMap X θ ≫ barEval X m = barEval X n := by
  have h (F : Fin (n.unop.len + 1) ⥤ FinPt) {a b c d} (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) {K} (f : F.obj d ⟶ K) (x) :
      X.map (F.map w ≫ f) (X.map (F.map v) (X.map (F.map u) x)) = X.map f (X.map (F.map (u ≫ v ≫ w)) x) := by
    simp only [Functor.map_comp, ConcreteCategory.comp_apply]
  exact GammaSet₂.hom_ext fun K x => h (x.1 ⋙ Gam.ι) _ _ _ x.2.2 x.2.1

lemma bar_map_eval {X Y : GammaSet₂} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    (bar.map f).app n ≫ barEval Y n = barEval X n ≫ f := by
  have h {a b c} (u : a ⟶ b) (v : b ⟶ c) (x) : Y.map v (Y.map u (f.app _ x)) = f.app _ (X.map v (X.map u x)) := by simp
  exact GammaSet₂.hom_ext fun K x => h _ x.2.2 x.2.1

def flatResolutionEval : flatResolution ⟶ 𝟭 GSp where
  app X :=
    { app n := barEval (X.obj n) n
      naturality n m θ := (Category.assoc _ _ _).trans
        ((congrArg ((bar.map (X.map θ)).app n ≫ ·) (barMap_eval (X.obj m) θ)).trans (bar_map_eval (X.map θ) n)) }
  naturality _ _ f := NatTrans.ext (funext fun n => bar_map_eval (f.app n) n)

section chains
variable (R : Type) [CommRing R]
def stableSimplicialChains : GSp ⥤ SimplicialObject (ModuleCat.{0} R) := flatResolution ⋙ underivedChains R
def resolvedToUnderivedChains : stableSimplicialChains R ⟶ underivedChains R := Functor.whiskerRight flatResolutionEval (underivedChains R)
def ch : GSp ⥤ ChainComplex (ModuleCat.{0} R) ℕ := stableSimplicialChains R ⋙ alternatingFaceMapComplex _
def H (i : ℕ) : GSp ⥤ ModuleCat.{0} R := ch R ⋙ HomologicalComplex.homologyFunctor _ _ i
def IsEqv {X Y : GSp} (f : X ⟶ Y) : Prop := QuasiIso ((ch R).map f)
def Acyclic (X : GSp) : Prop := ∀ i, IsZero ((H R i).obj X)
end chains

def stableHomologyEquivalences (p : ℕ) (I : Type) [SmallCategory I] : MorphismProperty (I ⥤ GSp) := fun _ _ f => ∀ i, IsEqv (ZMod p) (f.app i)

abbrev HomotopyCategoryOfSpectra (p : ℕ) (I : Type) [SmallCategory I] := (stableHomologyEquivalences p I).Localization
abbrev toHo (p : ℕ) (I : Type) [SmallCategory I] : (I ⥤ GSp) ⥤ HomotopyCategoryOfSpectra p I := (stableHomologyEquivalences p I).Q

end ArtinAllFields.GammaSpaceModel
