import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RingActions
import Mathlib.Data.Matrix.Basic

noncomputable section

namespace FormsAsCovers.Hall.Angles

open CategoryTheory Limits RamanujanBound
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField)

attribute [local instance] Abelian.hasFiniteBiproducts

class Split (R : Type) [Ring R] [BigLength R] : Prop where
  out (M : ModuleCat.{0} R) : elen M ≠ ⊤ → ∃ (P : ModuleCat.{0} R) (f : P ⟶ M), Projective P ∧ elen (kernel f) = 0 ∧ elen (cokernel f) = 0

structure Pencil (ι : Type) (C : Type*) [Category C] where
  src : C
  tgt : C
  map : ι → (src ⟶ tgt)

structure Rep (ι : Type) where
  P : Type
  Q : Type
  [finP : Fintype P]
  [finQ : Fintype Q]
  mat : ι → Matrix P Q ℚ

attribute [instance] Rep.finP Rep.finQ

variable {ι κ : Type} [Fintype ι] [Fintype κ] {C : Type*} [Category C] [Abelian C] [Linear ℚ C] [SemiLength C]

def kron {P Q : Type} [Fintype P] [Fintype Q] (y : ι → Matrix P Q ℚ) {A B : C} (f : ι → (A ⟶ B)) : (⨁ fun _ : P => A) ⟶ ⨁ fun _ : Q => B :=
  biproduct.matrix fun p q => ∑ i, y i p q • f i

namespace Pencil

structure Hom (A B : Pencil ι C) where
  src : A.src ⟶ B.src
  tgt : A.tgt ⟶ B.tgt
  comm (i) : A.map i ≫ tgt = src ≫ B.map i

def size (A : Pencil ι C) : ℝ := len A.src + len A.tgt

abbrev quot (A : Pencil ι C) {B : C} (u : B ⟶ A.tgt) : Pencil ι C := ⟨A.src, cokernel u, fun i => A.map i ≫ cokernel.π u⟩

def gain (g : Pencil ι C → ℝ) (A : Pencil ι C) {B : C} (u : B ⟶ A.tgt) : ℝ := g A - g (A.quot u)

structure Cut {A A' : Pencil ι C} (s : κ → A.Hom A') (m : ℕ) where
  B : Pencil ι C
  B' : Pencil ι C
  t : κ → B.Hom B'
  u : Fin m → A.Hom B
  u' : Fin m → A'.Hom B'
  comm (k l) : (s k).tgt ≫ (u' l).tgt = (u l).tgt ≫ (t k).tgt

def Cut.value {A A' : Pencil ι C} {s : κ → A.Hom A'} {m : ℕ} (c : Cut s m) (g g' : Pencil ι C → ℝ) : ℝ :=
  gain g' c.B' (biproduct.desc fun l => (c.u' l).tgt) - gain g c.B (biproduct.desc fun l => (c.u l).tgt)

end Pencil

namespace Rep

def size (y : Rep ι) : ℕ := Fintype.card y.P + Fintype.card y.Q

def corank (y : Rep ι) (A : Pencil ι C) : ℝ := len (cokernel (kron y.mat A.map))

end Rep

abbrev Pencil.join (A : Pencil ι C) {B : C} (s : κ → (B ⟶ A.tgt)) : Pencil (ι ⊕ κ) C :=
  ⟨A.src ⊞ B, A.tgt, Sum.elim (biprod.fst ≫ A.map ·) (biprod.snd ≫ s ·)⟩

class Acts (F : Type) [OpField F] (V : Type 1) [Category.{0} V] [Abelian V] [SemiLength V] where
  M : Type 1
  [category : Category.{1} M]
  [abelian : Abelian M]
  [length : SemiLength M]
  T : LenFunctor ℤ V M 1
  ρ (X : V) : F →+* End (T.obj X)
  natural {X Y : V} (f : X ⟶ Y) (x : F) : act (ρ X) x ≫ T.map f = T.map f ≫ act (ρ Y) x
  spectators {X : V} {α : Type} [Finite α] (f : α → (X ⟶ X)) {S : Set Site} : S.Countable → ∃ σ : F →+* End (T.obj X),
    (∀ a x, act σ x ≫ T.map (f a) = T.map (f a) ≫ act σ x) ∧ (∀ x, GaussianFoundations.Laurent.Lies S x → act σ x = act (ρ X) x) ∧
      ∀ x, GaussianFoundations.Laurent.Lies Sᶜ x → ∃ (Y : V) (a b : Y ⟶ X), IsIso (T.map a) ∧ T.map a ≫ act σ x = T.map b

attribute [instance_reducible, instance] Acts.category Acts.abelian Acts.length

abbrev Model (F ι : Type) := F × (ι → F)

def Model.corank {F : Type} [OpField F] {V : Type 1} [Category.{0} V] [Abelian V] [SemiLength V] [h : Acts F V] (y : Model F ι) (A : Pencil ι V) : ℝ :=
  ‖y.1‖ * len A.tgt - rank (∑ i, h.T.map (A.map i) ≫ act (h.ρ A.tgt) (y.1 * y.2 i))

variable (F : Type) [OpField F] {J : Type 1} {V : J → Type 1} [∀ j, Category.{0} (V j)] [∀ j, Abelian (V j)] [∀ j, SemiLength (V j)] [∀ j, Acts F (V j)]

def ExplicitWith (c : ℝ) (g : ∀ j, Pencil ι (V j) → ℝ) : Prop :=
  0 ≤ c ∧ ∀ η > 0, ∃ y : Model F ι, ∀ j A, |c * y.corank A - g j A| ≤ η * A.size

def Explicit (g : ∀ j, Pencil ι (V j) → ℝ) : Prop := ∃ c, ExplicitWith F c g

variable (κ) in
def HasGeneric (g g' : ∀ j, Pencil ι (V j) → ℝ) : Prop :=
  ∃ c ≥ 0, ∀ η > 0, ∃ z : Model F (ι ⊕ κ), ∀ j (A A' : Pencil ι (V j)) (s : κ → A.Hom A'),
    (∃ e : Pencil.Cut s 1, c * z.corank (A'.join fun k => (s k).tgt) ≤ e.value (g j) (g' j) + η * (A.size + A'.size)) ∧
    ∀ e : Pencil.Cut s 1, e.value (g j) (g' j) ≤ c * z.corank (A'.join fun k => (s k).tgt) + η * (e.B.size + e.B'.size)

end FormsAsCovers.Hall.Angles
