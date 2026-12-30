import Gln.GaussianModel.Ramanujan.LengthCategory.Basic

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound

universe w

variable (K : Type*) [Ring K] {P : Type*} [Category P]

structure Common (C C' : Type*) [Category C] [Abelian C] [SemiLength C] [Linear K C] [Category C'] [Abelian C'] [SemiLength C'] [Linear K C'] where
  D : Type w
  [category : Category.{w} D]
  [abelian : Abelian D]
  [linear : Linear K D]
  [length : Length D]
  J : LenFunctor K C D 1
  J' : LenFunctor K C' D 1

attribute [instance high] Common.category Common.abelian Common.linear Common.length

variable {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C']

noncomputable abbrev subformula (F : P ⥤ C) {N V Z : P} (a : N ⟶ V) (b : N ⟶ Z) : kernel (F.map b) ⟶ F.obj V := kernel.ι _ ≫ F.map a

variable [SemiLength C] [Linear K C] [SemiLength C'] [Linear K C']

structure Gluing (F : P ⥤ C) (F' : P ⥤ C') extends Common.{w} K C C' where
  app (V : P) : J.obj (F.obj V) ⟶ J'.obj (F'.obj V)
  naturality {U V : P} (f : U ⟶ V) : J.map (F.map f) ≫ app V = app U ≫ J'.map (F'.map f)

variable {K} {F : P ⥤ C} {F' : P ⥤ C'}

def Gluing.IsGeneric (g : Gluing.{w} K F F') : Prop :=
  ∀ {V : P} {X : C} {Y : C'} (p : X ⟶ F.obj V) (q : F'.obj V ⟶ Y) {c : ℝ},
    (∀ {N Z : P} (a : N ⟶ V) (b : N ⟶ Z), c ≤ rank (p ≫ cokernel.π (subformula F a b)) + rank (subformula F' a b ≫ q)) →
      c ≤ rank (g.J.map p ≫ g.app V ≫ g.J'.map q)

end FormsAsCovers.Hall
