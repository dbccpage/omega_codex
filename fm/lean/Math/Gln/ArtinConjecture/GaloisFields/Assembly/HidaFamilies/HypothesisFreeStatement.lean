import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
import Gln.ArtinConjecture.GaloisFields.Families.Statements.LevelSets
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
set_option autoImplicit false
namespace ArtinGalois.Fam.FAsmB
open ArtinGalois.Fam

structure Lend : Prop where
  uniqueComplexParameter : UniqueComplexParameter₂
  baseChangeInfinity : BaseChangeAtInfinityOfMultOne
  cenParC : F8B_hk2.CenParC
  parC1 : F8B_hk2.HeckeCharComplexParameter
  normA : F8B_hk2.IdeleNormProperties
  isotypicOfSameSpace₂ : F8B_lev.IsotypicOfSameSpace
  levDn : F8B_lev.LevDn
  levUp : F8B_lev.LevUp
  nInRat : N_InRat

def AutomorphicInputsOfKnown : Prop := ∀ [CanP], Lend → AutomorphicInputsOfLocalLanglands
def AxisWeightMapOfAutomorphicInputs : Prop := ∀ [CanP], AutomorphicInputs → AxisWeightMapUnique
def BasicConclusionOfAutomorphicInputs : Prop := ∀ [CanP], F8B_hk2.CenParC → AutomorphicInputs → ComplexFreeFamilyTheorems
def N_Val : Prop := ∀ [CanP], AutomorphicInputs → InertHeckePolyShape
def N_Loc : Prop := ∀ [CanP], DescentLocalParameters.InducedLocalGlobalCompatAboveP → AutomorphicInputs → DescentLocalParameters
end ArtinGalois.Fam.FAsmB
