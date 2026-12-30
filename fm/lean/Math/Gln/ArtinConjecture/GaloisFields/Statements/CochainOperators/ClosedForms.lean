import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.Commutation
set_option autoImplicit false
namespace ArtinGalois.Fam
def DescendedLatticeFreeSpanningAllBases : Prop := ∀ B : Base, DescendedLatticeFreeSpanning (B := B)
def DescendedLatticeIntegralStableAllBases : Prop := ∀ B : Base, DescendedLatticeIntegralStable (B := B)
def DiagonalPreservesLatticeAllBases : Prop := ∀ B : Base, NormalisedDiagonalPreservesLattice (B := B)
def BasicWeightGaloisActionExistsAllBases : Prop := ∀ B : Base, BasicWeightGaloisActionExists (B := B)
def LevelSubgroupOpenCompactAllBases : Prop := ∀ B : Base, LevelSubgroupOpenCompact (B := B)
def LevelHasTorsionFreeFactorAllBases : Prop := ∀ B : Base, LevelHasTorsionFreeFactor (B := B)
def LevelActionOnCoefficientsExistsAllBases : Prop := ∀ B : Base, LevelActionOnCoefficientsExists (B := B)
def SphericalHeckeOperatorsExistAllBases : Prop := ∀ B : Base, SphericalHeckeOperatorsExist (B := B)
def UpOperatorsExistAllBases : Prop := ∀ B : Base, UpOperatorsExist (B := B)
def HeckeAlgebraOperatorsExistAllBases : Prop := ∀ B : Base, HeckeAlgebraOperatorsExist (B := B)
def PositiveOperatorsExistAllBases : Prop := ∀ B : Base, PositiveOperatorsExist (B := B)
def GaloisOperatorsExistAllBases : Prop := ∀ B : Base, GaloisOperatorsExist (B := B)
def DistinctPlacesCommuteAllBases : Prop := ∀ B : Base, OperatorsAtDistinctPlacesCommute (B := B)
def Lem5A : Prop := ∀ B : Base, Lem5 (B := B)
end ArtinGalois.Fam
