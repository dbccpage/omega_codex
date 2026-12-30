import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
def ClassInjectiveOfRepresentative : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → FormTransportInjective → ClassTransportInjective
def ClassAdditiveOfRepresentative : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → ClassTransportAdditive
def ClassKunnethOfRepresentative : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → CochainIffHarmonic → ClassTransportKunneth
def ClassGenEigenOfRepresentative : Prop := CentralInvariantRepresentative → ClassTransportWellDefined → ClassTransportGenEigenspace
end ArtinGalois.HarmonicFormComparison
