import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

abbrev level (K : FinPt) : GSp ⥤ SSet.{0} := (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj K)
abbrev levelMap {K L : FinPt} (f : K ⟶ L) : level K ⟶ level L :=
  (Functor.whiskeringRight _ _ _).map ((evaluation _ _).map f)

abbrev cst : SSet.{0} ⥤ GSp := (Functor.whiskeringRight _ _ _).obj (Functor.const FinPt)

def GammaSet₂.unit : GammaSet₂ where
  obj K := Option K
  map f := ↾fun x => x.bind f.fn
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by cases x <;> rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by cases x <;> rfl

abbrev sphere : GSp := disc.obj GammaSet₂.unit

def free : SSet.{0} ⥤ GSp := cst ⋙ tensorRight sphere

def Reduced (X : GSp) : Prop := ∀ n, Nonempty (Unique ((X.obj n).obj .nil))

def collapse : Arrow GSp ⥤ GSp where
  obj f := pushout f.hom (CartesianMonoidalCategory.toUnit f.left)
  map u := pushout.map _ _ _ _ u.right (𝟙 _) u.left (Arrow.w u).symm (Subsingleton.elim _ _)
  map_id _ := by apply pushout.hom_ext <;> simp
  map_comp _ _ := by apply pushout.hom_ext <;> simp [pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc]

def smashPair {A B : SSet.{0}} (i : A ⟶ B) : GSp ⥤ GSp :=
  ({ obj X := Arrow.mk (cst.map i ▷ X)
     map f := Arrow.homMk (cst.obj A ◁ f) (cst.obj B ◁ f) rfl
     map_id _ := rfl
     map_comp _ _ := rfl } : GSp ⥤ Arrow GSp) ⋙ collapse

def susp (n : ℕ) : GSp ⥤ GSp := smashPair (SSet.boundary n).ι

def piType (J : Type) : (J → Type) ⥤ Type where
  obj X := ∀ j, X j
  map f := ↾fun x j => f j (x j)
  map_id _ := rfl
  map_comp _ _ := rfl

def reducedProductType {J : Type} (l : Filter J) : (J → Type) ⥤ Type where
  obj X := l.Product X
  map {X Y} f := ↾(Quotient.map' (s₁ := l.productSetoid X) (s₂ := l.productSetoid Y) (fun x j => f j (x j))
    fun _ _ h => Filter.Eventually.mono h fun j e => congrArg (f j) e)
  map_id _ := ConcreteCategory.hom_ext _ _ (by rintro ⟨x⟩; rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (by rintro ⟨x⟩; rfl)

def famFlip (J : Type) (C D : Type*) [Category* C] [Category* D] : (J → C ⥤ D) ⥤ C ⥤ (J → D) where
  obj X := Functor.pi' X
  map f := { app c j := (f j).app c, naturality _ _ g := funext fun j => (f j).naturality g }
  map_id _ := rfl
  map_comp _ _ := rfl

def levelwise {J : Type} (F : (J → Type) ⥤ Type) : (J → GSp) ⥤ GSp :=
  famFlip J _ GammaSet₂ ⋙ (Functor.whiskeringRight _ _ _).obj (famFlip J FinPt Type ⋙ (Functor.whiskeringRight _ _ _).obj F)

def pi (J : Type) : (J → GSp) ⥤ GSp := levelwise (piType J)
def rprod {J : Type} (l : Filter J) : (J → GSp) ⥤ GSp := levelwise (reducedProductType l)

def piProj {J : Type} (X : J → GSp) (j : J) : (pi J).obj X ⟶ X j where
  app _ := { app _ := ↾fun x => x j, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

def toReducedProduct {J : Type} (l : Filter J) : pi J ⟶ rprod l where
  app _ := { app _ := { app _ := ↾fun x => _root_.Quotient.mk (l.productSetoid _) x, naturality _ _ _ := rfl }, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

abbrev SimplicialGammaGroup : Type 1 := SimplicialObject (FinPt ⥤ GrpCat.{0})
abbrev ofGrp : SimplicialGammaGroup ⥤ GSp := (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj (forget GrpCat))

structure Special (X : GSp) : Prop where
  reduced : Reduced X
  lift (K L : FinPt) (n : ℕ) : HasLiftingProperty (SSet.boundary.{0} n).ι
    (CartesianMonoidalCategory.lift ((levelMap (FinPt.prl K L)).app X) ((levelMap (FinPt.prr K L)).app X))

section
variable (R : Type) [CommRing R]

def push (V : Type) [AddCommGroup V] {K L : FinPt} (f : K ⟶ L) : (K →₀ V) →+ (L →₀ V) :=
  Finsupp.liftAddHom fun k => (f.fn k).elim 0 Finsupp.singleAddHom

@[simp] lemma push_single {V : Type} [AddCommGroup V] {K L : FinPt} (f : K ⟶ L) (k : K) (v : V) :
    push V f (.single k v) = (f.fn k).elim 0 (.single · v) := by
  rw [push, Finsupp.liftAddHom_apply_single]; cases f.fn k <;> rfl

def em : ModuleCat.{0} R ⥤ GammaSet₂ where
  obj V :=
    { obj K := K →₀ V
      map f := ↾(push V f)
      map_id K := ConcreteCategory.hom_ext _ _ <| DFunLike.congr_fun (f := push V (𝟙 K)) (g := .id _) <|
        Finsupp.addHom_ext fun k v => by simp
      map_comp f g := ConcreteCategory.hom_ext _ _ <|
        DFunLike.congr_fun (f := push V (f ≫ g)) (g := (push V g).comp (push V f)) <|
        Finsupp.addHom_ext fun k v => by cases h : f.fn k <;> simp [h] }
  map {V V'} φ :=
    { app _ := ↾(Finsupp.mapRange φ (map_zero _))
      naturality _ _ f := ConcreteCategory.hom_ext _ _ <|
        DFunLike.congr_fun (f := (Finsupp.mapRange.addMonoidHom φ.hom.toAddMonoidHom).comp (push V f))
          (g := (push V' f).comp (Finsupp.mapRange.addMonoidHom φ.hom.toAddMonoidHom)) <|
        Finsupp.addHom_ext fun k v => by cases h : f.fn k <;> simp [h] }
  map_id _ := GammaSet₂.hom_ext fun _ _ => Finsupp.ext fun _ => rfl
  map_comp _ _ := GammaSet₂.hom_ext fun _ _ => Finsupp.ext fun _ => rfl

abbrev sem : SimplicialObject (ModuleCat.{0} R) ⥤ GSp := (Functor.whiskeringRight _ _ _).obj (em R)

variable (I : Type) [SmallCategory I]

abbrev each {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) : (I ⥤ C) ⥤ (I ⥤ D) :=
  (Functor.whiskeringRight _ _ _).obj F

def pack {ι : Type} (c : ComplexShape ι) :
    (I ⥤ HomologicalComplex (ModuleCat.{0} R) c) ⥤ HomologicalComplex (I ⥤ ModuleCat.{0} R) c where
  obj X :=
    { X a := X ⋙ HomologicalComplex.eval _ _ a
      d a b := { app i := (X.obj i).d a b, naturality _ _ f := (X.map f).comm a b }
      shape a b h := NatTrans.ext (funext fun i => (X.obj i).shape a b h)
      d_comp_d' a b c _ _ := NatTrans.ext (funext fun i => (X.obj i).d_comp_d a b c) }
  map f :=
    { f a := Functor.whiskerRight f _
      comm' a b _ := NatTrans.ext (funext fun i => (f.app i).comm a b) }
  map_id _ := rfl
  map_comp _ _ := rfl

scoped instance instHasDerivedCategoryFunctorModuleCat : HasDerivedCategory.{1} (I ⥤ ModuleCat.{0} R) := HasDerivedCategory.standard _

abbrev D := DerivedCategory (I ⥤ ModuleCat.{0} R)

def complexToDerived : (I ⥤ ChainComplex (ModuleCat.{0} R) ℕ) ⥤ D R I :=
  pack R I _ ⋙ ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q

lemma isIso_complexToDerived_iff {X Y : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} (f : X ⟶ Y) :
    IsIso ((complexToDerived R I).map f) ↔ ∀ i, QuasiIso (f.app i) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans <|
    (HomologicalComplex.quasiIso_extendMap_iff ((pack R I _).map f) ComplexShape.embeddingDownNat).trans <|
    HomologicalComplex.quasiIso_iff_evaluation _

def toD : (I ⥤ SimplicialObject (ModuleCat.{0} R)) ⥤ D R I := each I (alternatingFaceMapComplex _) ⋙ complexToDerived R I

def chD : (I ⥤ GSp) ⥤ D R I := each I (stableSimplicialChains R) ⋙ toD R I
end

def homotopyChains (p : ℕ) (I : Type) [SmallCategory I] : HomotopyCategoryOfSpectra p I ⥤ D (ZMod p) I :=
  Localization.Construction.lift (chD (ZMod p) I) fun _ _ _ hf => (isIso_complexToDerived_iff _ _ _).2 hf

def homotopyChainsFac (p : ℕ) (I : Type) [SmallCategory I] : toHo p I ⋙ homotopyChains p I ≅ chD (ZMod p) I :=
  eqToIso (Localization.Construction.fac _ _)

def conjMap {A B C : Type*} [Category* A] [Category* B] [Category* C] {L : A ⥤ B} {F : B ⥤ C} {G : A ⥤ C} (e : L ⋙ F ≅ G)
    {X Y : A} (f : L.obj X ⟶ L.obj Y) : G.obj X ⟶ G.obj Y := e.inv.app X ≫ F.map f ≫ e.hom.app Y

def chMap {p : ℕ} {I : Type} [SmallCategory I] {X Y : I ⥤ GSp} (f : (toHo p I).obj X ⟶ (toHo p I).obj Y) :
    (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y := conjMap (homotopyChainsFac p I) f

def Spherical {p : ℕ} {I : Type} [SmallCategory I] (X Y : I ⥤ GSp)
    (φ : (chD (ZMod p) I).obj X ⟶ (chD (ZMod p) I).obj Y) : Prop :=
  ∃ (Z : I ⥤ GSp) (f : X ⟶ Z) (s : Y ⟶ Z), stableHomologyEquivalences p I s ∧ φ ≫ (chD _ I).map s = (chD _ I).map f

end ArtinAllFields.GammaSpaceModel
