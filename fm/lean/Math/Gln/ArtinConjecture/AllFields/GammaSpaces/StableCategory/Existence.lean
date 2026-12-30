import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Main
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.Products.StableCategory
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.StableWeakPullback.WeakPullback
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (p : ℕ) [Fact p.Prime] (I : Type) [SmallCategory I]

theorem nonempty_stab : Nonempty (Stab p I) := StableCategory.nonempty_stab p I

variable {p I}

theorem exists_lift {A B C E : I ⥤ GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} [Mono f] (s : IsPushout f g u v)
    {Z : HomotopyCategoryOfSpectra p I} (b : Z ⟶ (toHo p I).obj B) (c : Z ⟶ (toHo p I).obj C) (h : b ≫ (toHo p I).map u = c ≫ (toHo p I).map v) :
    ∃ a, a ≫ (toHo p I).map f = b ∧ a ≫ (toHo p I).map g = c :=
  ArtinAllFieldsProofs.StableLifting.exists_lift_of_stab (nonempty_stab p I).some s b c h

theorem Stab.family (S : Stab p I) {J : Type} (A : J → S.T) (n : ℤ) (h : ∀ j, (S.ch.obj (A j)).IsLE n) :
    HasProduct A ∧ PreservesLimit (Discrete.functor A) S.ch := Prods.family S inferInstance inferInstance A n h

end ArtinAllFields.GammaSpaceModel
