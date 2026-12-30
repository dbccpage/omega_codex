import Mathlib
open CategoryTheory Limits
namespace ArtinAllFields.GammaSpaceModel

structure Hull {C D : Type 1} [Category.{1} C] [Preadditive C] [Category.{1} D] [Preadditive D] [HasShift D ℤ]
    {F : C ⥤ C} {G : C ⥤ D} (θ : F ⋙ G ≅ G ⋙ shiftFunctor D (1 : ℤ)) where
  T : Type 1
  [cat : Category.{1} T]
  [preadditive : Preadditive T]
  [zero : HasZeroObject T]
  [shift : HasShift T ℤ]
  [additive : ∀ n : ℤ, (shiftFunctor T n).Additive]
  ι : C ⥤ T
  [full : ι.Full]
  [faithful : ι.Faithful]
  [ι_additive : ι.Additive]
  σ : F ⋙ ι ≅ ι ⋙ shiftFunctor T (1 : ℤ)
  ch : T ⥤ D
  [commShift : ch.CommShift ℤ]
  [chains_additive : ch.Additive]
  [reflects : ch.ReflectsIsomorphisms]
  e : ι ⋙ ch ≅ G
  compat (X : C) : ch.map (σ.hom.app X) ≫ (ch.commShiftIso (1 : ℤ)).hom.app (ι.obj X) ≫ (e.hom.app X)⟦(1 : ℤ)⟧' =
    e.hom.app (F.obj X) ≫ θ.hom.app X
  ess (A : T) : ∃ n : ℕ, ι.essImage (A⟦(n : ℤ)⟧)

attribute [instance] Hull.cat Hull.preadditive Hull.zero Hull.shift Hull.additive Hull.full Hull.faithful Hull.ι_additive
  Hull.commShift Hull.chains_additive Hull.reflects

end ArtinAllFields.GammaSpaceModel
