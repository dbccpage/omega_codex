import Gln.ArtinConjecture.SolubleLayers.Main.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.QuadraticExtensionCase
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.AuxiliaryPrimes
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactReciprocity
import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuousModels
set_option autoImplicit false

namespace ArtinGalois.J6

def PartnerArch : Prop := ArtinSoluble.Main.LayerFamilies.Arch

def PartnerBC : Prop := ∀ {k₀ : ∀ (p : ℕ) [Fact p.Prime], ℕ}, ArtinGalois.BNodes33.ImpLargeC (ArtinSoluble.Main.Cond.steep k₀) → ArtinGalois.BEnd.TheoremB0_3'

end ArtinGalois.J6
