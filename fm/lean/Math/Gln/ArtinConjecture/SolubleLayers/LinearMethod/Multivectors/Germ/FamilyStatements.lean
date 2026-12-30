import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamilyPatching
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamilyLimits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.EulerPolynomials
namespace ArtinSoluble.L.Multivectors.Germ.Partner
open ArtinGalois.Fam (Datum Loci FamilyThroughAnchor UnrAt SatAt PolynomialTendsto)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

variable (D) in
def IsMax : Prop := D.P = ∅ ∧ ∀ u : RamanujanSelberg.Pl D.F, ↑J.p ∈ u.asIdeal → ¬ D.nn ≤ u.asIdeal

end ArtinSoluble.L.Multivectors.Germ.Partner
