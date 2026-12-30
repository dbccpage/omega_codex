import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.Induction

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.NoncuspidalSmallHeckeInputs
open ArtinGalois.NoncuspidalSpectrum ArtinGalois.SmallHeckeOperators ArtinGalois.SmallOperatorLemmas ArtinGalois.SatakeMultiplicativity ArtinGalois.SatakeNonzeroParameters

def SmallOperatorLemmasAndSatake : Prop := ArtinGalois.SatakeNonzeroParameters.L3n ∧ ArtinGalois.SmallOperatorLemmas.L2 ∧ ArtinGalois.SatakeNonzeroParameters.FarUnionLaurentTorus ∧ ArtinGalois.SatakeNonzeroParameters.FarUnionHeckeNonzero ∧ CountForms ∧ ArtinGalois.SatakeNonzeroParameters.SatakeMulNonzero

def NoncuspidalGLOfInputs : Prop := L4 → SmallOperatorLemmasAndSatake → NoncuspidalEisensteinGL

def NoncuspidalUnitaryOfInputs : Prop := L4 → SmallOperatorLemmasAndSatake → NoncuspidalEisensteinUnitary

def CuspidalUnitaryOfInputs : Prop := L4 → SmallOperatorLemmasAndSatake → CuspidalOfNonEisensteinUnitary

end ArtinGalois.NoncuspidalSmallHeckeInputs

end
