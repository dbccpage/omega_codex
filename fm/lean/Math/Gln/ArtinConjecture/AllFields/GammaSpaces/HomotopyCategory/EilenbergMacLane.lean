import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.Fractions
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.Suspension
import Gln.ArtinConjecture.AllFields.GammaSpaces.Products.HomotopyCategory
import Gln.ArtinConjecture.AllFields.GammaSpaces.EilenbergMacLane.Main
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I]

theorem exists_suspHo : ∃ F : HomotopyCategoryOfSpectra p I ⥤ HomotopyCategoryOfSpectra p I, Nonempty (toHo p I ⋙ F ≅ each I (susp 1) ⋙ toHo p I) ∧ F.Full ∧ F.Faithful ∧
    ∀ X : I ⥤ GSp, (∀ i, IsZero ((H (ZMod p) 0).obj (X.obj i))) → F.essImage ((toHo p I).obj X) := HoSusp.main

instance : HasProducts.{0} (HomotopyCategoryOfSpectra p I) := Prods.hasProducts_Ho p I
instance (J : Type) : PreservesLimitsOfShape (Discrete J) (homotopyChains p I) := Prods.preserves_homotopyChains p I J

theorem bijective_em (adj : lin (ZMod p) ⊣ em (ZMod p)) (X : I ⥤ GSp) (N : I ⥤ SimplicialObject (ModuleCat.{0} (ZMod p))) :
    Function.Bijective fun f : (toHo p I).obj X ⟶ (toHo p I).obj (N ⋙ sem _) =>
      chMap f ≫ (toD (ZMod p) I).map (X := (N ⋙ sem _) ⋙ stableSimplicialChains _) (Y := N)
        (Functor.whiskerLeft N (Functor.whiskerLeft (sem _) (resolvedToUnderivedChains _) ≫ (adj.whiskerRight SimplexCategoryᵒᵖ).counit)) :=
  DerivedAdjunctionRoofs.bijective_em adj X N

end ArtinAllFields.GammaSpaceModel
