import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.ConstantTermStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.SpectralBound
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.NonzeroParameterStatements

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.PseudoEisensteinInduction
open ArtinGalois.NoncuspidalSpectrum

def NoncuspidalGLOfSmallHecke : Prop := L4 → ArtinGalois.SatakeNonzeroParameters.L3n → NoncuspidalEisensteinGL

def NoncuspidalUnitaryOfSmallHecke : Prop := L4 → ArtinGalois.SatakeNonzeroParameters.L3n → NoncuspidalEisensteinUnitary

def CuspidalUnitaryOfSmallHecke : Prop := L4 → ArtinGalois.SatakeNonzeroParameters.L3n → CuspidalOfNonEisensteinUnitary

def OnlyIsobaricPresentGLInduction : Prop :=
  NoncuspidalEisensteinGL → CuspGL → ParabolicEisensteinOfIsobaricGL → ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m → OnlyIsobaricPresentGL K m

end ArtinGalois.PseudoEisensteinInduction

end
