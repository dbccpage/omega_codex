import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.StandardAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.EntireRank
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
def LocalEntirenessOfLocalBound : Prop := ArtinGalois.RamifiedPlaceBounds.LocBdW → EntLocA
def BCCondBdY : Prop := ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆ → ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound → BCCondBd
end ArtinGalois.FamilyConductorBounds
namespace ArtinGalois.EntirenessBoundedConductor
def EntRankY : Prop := ArtinGalois.RamifiedPlaceBounds.MemCondW → EntRank
end ArtinGalois.EntirenessBoundedConductor
