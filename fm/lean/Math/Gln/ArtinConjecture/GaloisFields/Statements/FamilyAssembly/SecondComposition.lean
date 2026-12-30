import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.ApproximantsStatement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.TraceFormulaStatement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.RationalEulerStatement
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilySecondComposition
open ArtinGalois.Fam

def FixedComponentBaseChangeImplication : Prop := ∀ [CanP], FixedComponentDescentParts.Hyp → FixedComponentDescentBaseChange

def SecondConclusionWithTraces : Prop := ∀ [CanP], Up → CanHypTr → AutomorphicInputs → ComplexFreeFamilyTheorems → AnchorRecognitionFamilyTheorems → BaseChangeDescentFamilyTheorems ∧ FixedComponentDescentBaseChange

def J2 : Prop :=
  FamilyThroughAnchorImplication → RecognitionImplication → ArtinGalois.FA.F_degree → ArtinGalois.FA.CharpolyRootsAtPoint → ArtinGalois.FA.NormalDomainTensorNormal →
  N_F11_1 → SliceImplication → N_F11_2a → N_F11_2b →
  N_F12_0 → N_F12_1a → InvariantDescentImplication → TwistedEulerOfTraceFormula → FixedComponentDescentOfInputs → FixedComponentBaseChangeImplication →
  F12_three.CoefficientExtensionGeneration → F12_three.N_Lev → F12_three.MinimalPolynomialTheorem → F12_three.SeparationAboveOriginTheorem → F12_three.SeparatingHeckeElementOfParts → SecondConclusionWithTraces
end ArtinGalois.Fam.FamilySecondComposition
