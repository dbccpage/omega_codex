import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

open Pretriangulated
structure Stab (p : ℕ) (I : Type) [SmallCategory I] where
  T : Type 1
  [cat : Category.{1} T]
  [preadditive : Preadditive T]
  [zero : HasZeroObject T]
  [shift : HasShift T ℤ]
  [additive : ∀ n : ℤ, (shiftFunctor T n).Additive]
  [pretriangulated : Pretriangulated T]
  ι : HomotopyCategoryOfSpectra p I ⥤ T
  [full : ι.Full]
  [faithful : ι.Faithful]
  ch : T ⥤ D (ZMod p) I
  [commShift : ch.CommShift ℤ]
  [exact : ch.IsTriangulated]
  [reflects : ch.ReflectsIsomorphisms]
  chIso : ι ⋙ ch ≅ homotopyChains p I
  suspIso (n : ℕ) : each I (susp n) ⋙ toHo p I ⋙ ι ≅ toHo p I ⋙ ι ⋙ shiftFunctor T (n : ℤ)
  bounded (A : T) : ∃ n, (ch.obj A).IsLE n
  connective (A : T) : (ch.obj A).IsLE 0 ↔ ∃ X, Nonempty ((toHo p I ⋙ ι).obj X ≅ A)
  triangle {A B C E : I ⥤ GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f] : IsPushout f g u v →
    (∀ i, Acyclic (ZMod p) (C.obj i)) → ∃ δ, Triangle.mk ((toHo p I ⋙ ι).map f) ((toHo p I ⋙ ι).map u) δ ∈ distTriang T

attribute [instance] Stab.cat Stab.preadditive Stab.zero Stab.shift Stab.additive Stab.pretriangulated
  Stab.full Stab.faithful Stab.commShift Stab.exact Stab.reflects

end ArtinAllFields.GammaSpaceModel
