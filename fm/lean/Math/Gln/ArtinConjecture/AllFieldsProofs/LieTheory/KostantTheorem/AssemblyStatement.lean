import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.HomotopyFormulaStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.CasimirIdentityStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.CasimirScalarStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.LeviEigenvalueStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightTraceStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightDominanceStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightPermutationStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.NormInequalityStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.HullInequalityStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightEqualityStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def KostantHalfMultiBlockOfParts : Prop :=
  CanonicalAnticommutationRelations → KosHom1M → KosHom2M → KosLeviM → CasimirScalarJointIrreducible → LeviCasimirHighestWeightEigenvalue → KosTrJ → KosWtDomJ → KosWtPermJ → KosHull →
    KosFin → KosFinLe → KostantHalfMultiBlock

end ArtinAllFieldsProofs.P3_11
