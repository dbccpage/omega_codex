import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.Cone
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

open StableRange

abbrev deloopSphere (N : ℕ) : GSp ⥤ GSp := (sm (SSet.boundary N)).along

def assembly : level .one ⋙ free ⟶ 𝟭 GSp where
  app X := mkHom (Y := X) (fun n K => ↾fun x => (X.obj n).map (pnt x.2) x.1)
    (fun n _ _ u => ConcreteCategory.hom_ext _ _ fun x => (gammaSet_map_map (X.obj n) (pnt x.2) u x.1).symm)
    fun _ _ K θ => ConcreteCategory.hom_ext _ _ fun x => (NatTrans.naturality_apply (X.map θ) (pnt (K := K) x.2) x.1).symm
  naturality _ _ f := GSp.hom_ext fun n K x => (NatTrans.naturality_apply (f.app n) (pnt (K := K) x.2) x.1).symm

def StableRange.copy (k : Option Unit) (B : SSet.{0}) : B ⟶ (level .one).obj (free.obj B) := ⟨fun _ => ↾fun x => (x, k), fun _ _ _ => rfl⟩

lemma StableRange.copy_comp_level_map_assembly (X : GSp) : copy (some ()) _ ≫ (level .one).map (assembly.app X) = 𝟙 ((level .one).obj X) :=
  NatTrans.ext (funext fun n => (X.obj n).map_id .one)

def StableRange.smashAssembly {B : SSet.{0}} [B.Finite] (A : B.Subcomplex) (X : GSp) : cst.obj B ⊗ X ⟶ (sm A).on X :=
  mkHom (fun n K => ↾fun x => (X.obj n).map (cin (A.obj n) K x.1) x.2)
    (fun n K L u => ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom
      ((by gsimp [] : ∀ t, (X.obj n).map u ≫ (X.obj n).map (cin (A.obj n) L t) =
        (X.obj n).map (cin (A.obj n) K t) ≫ (((sm A).on X).obj n).map u) x.1) x.2)
    fun n m K θ => ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom
      ((by gsimp [] : ∀ t, (X.map θ).app K ≫ (X.obj m).map (cin (A.obj m) K (B.map θ t)) =
        (X.obj n).map (cin (A.obj n) K t) ≫ (((sm A).on X).map θ).app K) x.1) x.2

variable {X Y : GSp}

lemma StableRange.red_eq (h : Reduced X) (n) (x y : (X.obj n).obj .nil) : x = y := ((h n).some.uniq x).trans ((h n).some.uniq y).symm

def StableRange.basePt (h : Reduced X) : 𝟙_ GSp ⟶ base.obj X :=
  mkHom (fun n _ => ↾fun _ => (h n).some.default) (fun _ _ _ _ => rfl) fun _ m _ _ => ConcreteCategory.hom_ext _ _ fun _ => red_eq h m _ _

lemma StableRange.smashAssembly_subcomplex (h : Reduced X) {B : SSet.{0}} [B.Finite] (A : B.Subcomplex) :
    cst.map A.ι ▷ X ≫ smashAssembly A X = CartesianMonoidalCategory.toUnit _ ≫ basePt h ≫ (sm A).b.app X := by
  have (n K) (t : A.obj n) (x y) : (X.obj n).map (cin (A.obj n) K t) x = (X.obj n).map (FinPt.null .nil _) y := by
    rw [copower_inclusion_eq_null_of_mem t.2, red_eq h n y ((X.obj n).map (FinPt.null _ _) x), gammaSet_map_map, null_comp]
  exact GSp.hom_ext fun n K x => this n K x.1 x.2 _

def toDeloopSphere (N : ℕ) (h : Reduced X) : (susp N).obj X ⟶ (deloopSphere N).obj X := pushout.desc _ _ (smashAssembly_subcomplex h (SSet.boundary N))

lemma toDeloopSphere_naturality (N : ℕ) (hX : Reduced X) (hY : Reduced Y) (f : X ⟶ Y) :
    (susp N).map f ≫ toDeloopSphere N hY = toDeloopSphere N hX ≫ (deloopSphere N).map f := by
  have key {a b : Arrow GSp} (u : a ⟶ b) {Z Z' : GSp} (φ : Z ⟶ Z') (l r w l' r' w') (h : u.right ≫ l' = l ≫ φ) (h' : r' = r ≫ φ) :
      collapse.map u ≫ pushout.desc l' r' w' = pushout.desc l r w ≫ φ := by
    dsimp only [collapse]
    apply pushout.hom_ext <;> simp [pushout.inl_desc, pushout.inr_desc, pushout.inl_desc_assoc, pushout.inr_desc_assoc, h, h']
  refine key _ _ _ _ _ _ _ _ (GSp.hom_ext fun n K x => (NatTrans.naturality_apply (f.app n) _ x.2).symm) ?_
  rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc]
  exact congrArg (· ≫ _) (GSp.hom_ext fun n _ _ => red_eq hY n _ _)

end ArtinAllFields.GammaSpaceModel
