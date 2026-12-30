import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.TransportSurjective
import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
def ClassSquareOfParts : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → ClassTransportInjective → ClassTransportAdditive → ClassTransportGenEigenspace → ClassTransportKunneth → CochainIffHarmonic → HarmonicRepIsForm → ClassSquareEigenKunneth
def HarmAll : Prop := ArtinGalois.HarmonicCochainModel.C2a → ArtinGalois.HarmonicCochainModel.C2b → HarmInv → HarmCl ∧ HarmInj ∧ HarmIm
end ArtinGalois.HarmonicFormComparison
