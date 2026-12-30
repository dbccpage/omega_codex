import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Conclusions
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.ApproximantsStatement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.TraceFormulaStatement
import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.ArtinConjecture.SolubleLayers.Main.Defs
set_option autoImplicit false
namespace ArtinGalois.Fam.FPart
open ArtinSoluble.Main
def UpOf : Prop := ∀ [CanP], CanHyp → CanonEx → MatrixComplexFactorLocusClosed → OccurringPointsClosed → SimplePointLifting → SimplePointEtaleOverBase → SimplePointIdealCorollary → FamilyRecognition → FormsAreSimplePoints → FiniteOrderPointLemma → FiniteOrderSimplePointStructure → FamilyThroughBasePointExists → NonAbelianFiniteOrderPointTheorem → UniqueHidaFamilyThroughForm → Up
structure All : Prop where
  partF : FamilyTheorems
  out0 : ComplexFreeFamilyTheorems
  out1 : @AnchorRecognitionFamilyTheorems trueLoci
  out2 : @BaseChangeDescentFamilyTheorems trueLoci
  fixedComponentBaseChange : @FixedComponentDescentBaseChange trueLoci
  frob : @F8_cen.Frob trueLoci
def FamilyTheoremsOfFirstConclusion : Prop := FamilyAssemblyConclusions.FirstConclusionOfLocalGlobal → @Up trueLoci → @CanHypTr trueLoci → AutomorphicInputs → F8_cen.N_Units → F8B_hk2.CenParC → All
def FamilyTheoremsOfHypotheses : Prop := @Up trueLoci → @CanHypTr trueLoci → AutomorphicInputs → F8_cen.N_Units → F8B_hk2.CenParC → All
end ArtinGalois.Fam.FPart
