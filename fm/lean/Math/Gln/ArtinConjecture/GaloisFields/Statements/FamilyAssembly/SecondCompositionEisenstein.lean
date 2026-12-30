import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.SecondComposition
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.SecondComposition
open ArtinGalois.Fam ArtinGalois.Fam.FamilySecondComposition

def J2 : Prop :=
  ArtinGalois.FA.F_degree → ArtinGalois.FA.CharpolyRootsAtPoint → ArtinGalois.FA.NormalDomainTensorNormal → ExistsEisensteinPolynomial →
  N_F11_1 → SliceImplication → N_F11_2a → N_F11_2b →
  N_F12_0 → N_F12_1a → InvariantDescentImplication → TwistedEulerOfTraceFormula → FixedComponentDescentOfInputs → FixedComponentBaseChangeImplication →
  F12_three.CoefficientExtensionGeneration → F12_three.N_Lev → F12_three.MinimalPolynomialTheorem → F12_three.SeparationAboveOriginTheorem → F12_three.SeparatingHeckeElementOfParts → SecondConclusionWithTraces
end ArtinGalois.Fam.SecondComposition
