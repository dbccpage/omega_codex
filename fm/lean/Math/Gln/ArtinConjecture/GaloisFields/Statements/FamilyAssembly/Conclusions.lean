import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstCompositionValuations
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.SecondComposition
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.BaseComposition
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Statement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilyAssemblyConclusions
open ArtinGalois.Fam

def FirstConclusionOfLocalGlobal : Prop := DescentLocalParameters.InducedLocalGlobalCompatAboveP → F8_cen.N_Units → F8B_hk2.CenParC → Out1
def FamilySecondConclusion : Prop := FamilySecondComposition.SecondConclusionWithTraces
def F0F : Prop := FamilyBaseComposition.F0Q
end ArtinGalois.Fam.FamilyAssemblyConclusions
