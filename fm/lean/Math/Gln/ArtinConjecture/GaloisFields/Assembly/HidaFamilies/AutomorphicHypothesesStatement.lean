import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
import Gln.ArtinConjecture.GaloisFields.Families.Statements.LevelSets
set_option autoImplicit false
namespace ArtinGalois.Fam.FAsmD
open ArtinGalois.Fam
structure RemainingAutomorphicHypotheses : Prop where
  cenParC : F8B_hk2.CenParC
  parC1 : F8B_hk2.HeckeCharComplexParameter
  normA : F8B_hk2.IdeleNormProperties
  isotypicOfSameSpace₂ : F8B_lev.IsotypicOfSameSpace
  levDn : F8B_lev.LevDn
  levUp : F8B_lev.LevUp
def AutomorphicInputsOfCited : Prop := ∀ [CanP], RemainingAutomorphicHypotheses → AutomorphicInputsOfLocalLanglands
end ArtinGalois.Fam.FAsmD
