import Gln.GaussianModel.Ramanujan.LengthCategory.Homology
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Abelian.FunctorCategory

noncomputable section
namespace FormsAsCovers.Bound.Lift

open CategoryTheory Limits RamanujanBound Filter Topology

variable (J : Type) (P : Type 1) [SmallCategory J] [Category.{0} P] [Preadditive P]

structure View where
  C : LenCat ℚ
  F : P ⥤ C
  [additive : F.Additive]
  c : ℝ
  pos : 0 < c

attribute [instance] View.additive

variable {P}

def View.rank (V : View P) {X Y : P} (f : X ⟶ Y) : ℝ := V.c * RamanujanBound.rank (V.F.map f)

structure Alike {I : Type} (l : Filter I) (V W : I → View P) : Prop where
  bdd (X : P) : ∃ b, ∀ᶠ i in l, (V i).rank (𝟙 X) ≤ b
  tendsto {X Y : P} (f : X ⟶ Y) : Tendsto (fun i => (V i).rank f - (W i).rank f) l (𝓝 0)

structure Shape where
  mem (b : ℕ) (C : LenCat ℚ) : ObjectProperty (J ⥤ C)
  closed (b C) : (mem b C).IsClosedUnderFiniteProducts

attribute [instance] Shape.closed

variable {J} {J' : Type} [SmallCategory J']

namespace Shape
variable (A : Shape J) (C : LenCat ℚ)

abbrev Obj := ObjectProperty.FullSubcategory fun M : J ⥤ C => ∃ b, A.mem b C M

@[reducible] def row (a : J) : A.Obj C ⥤ C where
  obj M := M.obj.obj a
  map f := f.hom.app a

instance (a : J) : (A.row C a).Additive := ⟨rfl⟩

end Shape

structure Exact (A : Shape J) where
  val : LenCat ℚ → LenCat ℚ
  H (C : LenCat ℚ) : A.Obj C ⥤ val C
  additive (C) : (H C).Additive
  exact {C} (S : ShortComplex (A.Obj C)) : (∀ a, (S.map (A.row C a)).ShortExact) → (S.map (H C)).ShortExact
  bound : ∃ s : Multiset J, ∀ C M, len ((H C).obj M) ≤ (s.map fun a => len (M.obj.obj a)).sum

attribute [instance] Exact.additive

namespace Exact
variable {A : Shape J} (r : Exact A)

def rank (V : View P) {M N : J ⥤ P} (f : M ⟶ N) {b : ℕ} (m : A.mem b V.C (M ⋙ V.F)) (n : A.mem b V.C (N ⋙ V.F)) : ℝ :=
  V.c * RamanujanBound.rank ((r.H V.C).map (X := ⟨_, b, m⟩) (Y := ⟨_, b, n⟩) (ObjectProperty.homMk (Functor.whiskerRight f V.F)))

def IsContinuous : Prop := ∀ ⦃P : Type 1⦄ ⦃I : Type⦄ [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P] ⦃l : Filter I⦄ ⦃V W : I → View P⦄, Alike l V W →
  ∀ ⦃M N : J ⥤ P⦄ (f : M ⟶ N) ⦃b : ℕ⦄ (m : ∀ i, A.mem b _ (M ⋙ (V i).F)) (n : ∀ i, A.mem b _ (N ⋙ (V i).F))
    (m' : ∀ i, A.mem b _ (M ⋙ (W i).F)) (n' : ∀ i, A.mem b _ (N ⋙ (W i).F)),
    Tendsto (fun i => r.rank (V i) f (m i) (n i) - r.rank (W i) f (m' i) (n' i)) l (𝓝 0)

def Keeps (B : Shape J') : Prop := ∀ ⦃b C⦄ (M : J' ⥤ A.Obj C), (∀ a, B.mem b C (M ⋙ A.row C a)) → B.mem b _ (M ⋙ r.H C)

def IsLipschitz : Prop := ∃ s : Multiset J, ∀ {C} {M N : A.Obj C} (f : M ⟶ N), isoError ((r.H C).map f) ≤ (s.map fun a => isoError (f.hom.app a)).sum

end Exact

structure Rule (A : Shape J) extends Exact A where
  continuous : toExact.IsContinuous
  keeps : toExact.Keeps A

end FormsAsCovers.Bound.Lift
