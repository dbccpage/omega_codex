import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Pencil
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart
import Mathlib.RingTheory.FreeRing

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall.Angles

variable {R O : Type} [Ring R] [Norm R] [Neumann R] [Ring O] {D : Type*} [Category D] [Preadditive D] {ι p q : Type} [Fintype ι] [Fintype p] [Fintype q]

variable (R) in
abbrev Values := (BigLength.finite R).FullSubcategory

variable (R) in
abbrev unit : Values R := ⟨.of R R, (FinDim.ne_top (R := R) (M := R)).lt_top⟩

def scalar : R →+ (unit R ⟶ unit R) :=
  .mk' (fun c => ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R R c))) fun _ _ =>
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.toSpanSingleton_add ..))

theorem scalar_one : scalar (1 : R) = 𝟙 _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => mul_one (M := R) x))

theorem scalar_mul (a b : R) : scalar (a * b) = scalar a ≫ scalar b :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => (mul_assoc (G := R) x a b).symm))

structure Operates (A : Type) [Ring A] (X : D) where
  act : A →+ (X ⟶ X)
  one : act 1 = 𝟙 X
  mul (a b : A) : act (a * b) = act a ≫ act b

attribute [simp] Operates.one

def Operates.free {J : Type} {X : D} (f : J → (X ⟶ X)) : Operates (FreeRing J) X where
  act := .mk' (fun w => (FreeRing.lift (R := (End X)ᵐᵒᵖ) (fun j => .op (.of (f j))) w).unop.asHom) fun _ _ => by rw [map_add]; rfl
  one := by rw [AddMonoidHom.mk'_apply, map_one]; rfl
  mul _ _ := by rw [AddMonoidHom.mk'_apply, map_mul]; rfl

@[simp] theorem Operates.free_of {J : Type} {X : D} (f : J → (X ⟶ X)) (j) : (Operates.free f).act (.of j) = f j := by
  rw [Operates.free, AddMonoidHom.mk'_apply, FreeRing.lift_of]; rfl

def Operates.mat [HasFiniteBiproducts D] {A : Type} [Ring A] {X : D} (α : Operates A X) (m : Matrix p q A) : (⨁ fun _ : p => X) ⟶ ⨁ fun _ : q => X :=
  biproduct.matrix fun i j => α.act (m i j)

variable (R O D) in
structure Frame where
  G : Values R ⥤ D
  [additive : G.Additive]
  op : Operates O G

attribute [instance] Frame.additive

variable (R O) in
abbrev Word := FreeRing (R ⊕ O)

namespace Frame

variable (Φ : Frame R O D)

def words : Operates (Word R O) (Φ.G.obj (unit R)) := .free (Sum.elim (fun c => Φ.G.map (scalar c)) fun o => (Φ.op.act o).app _)

def lin (b : ι → O) (A : Pencil ι (Values R)) : Φ.G.obj A.src ⟶ Φ.G.obj A.tgt := ∑ i, Φ.G.map (A.map i) ≫ (Φ.op.act (b i)).app A.tgt

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

def corank (b : ι → O) (F : RankFn D) (A : Pencil ι (Values R)) : ℝ := F.dim (Φ.G.obj A.tgt) - F.r (Φ.lin b A)

end Frame

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

structure Realises {A : Type} [Ring A] {X : D} (α : Operates A X) (F : RankFn D) (c : ℝ) (φ : A →+* R) (x : R) : Prop where
  idem : x * x = x
  commute (a : A) : Commute (φ a) x
  rank {p q : Type} [Fintype p] [Fintype q] (m : Matrix p q A) : F.r (α.mat m) = c * mrank (m.map (φ · * x))

end GaussianCohomology.Angles
