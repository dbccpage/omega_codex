import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.DefiniteKappaSums
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SupercuspidalComponent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
namespace Crystallinity
open UnitaryTraceFormula
theorem crD_of (h : SpectralInputs) : CrD := by
  obtain ⟨h0, hl, -, -, -, -, -, lr, -, -, -, gp, -, -, -, -, -, -, -, -, gl, -⟩ := id h
  exact cRD h (uP h (kEY h)) (conjugatePlaceReduction_holds h0 lr gl) (fS0 h0 hl lr gp cAR) crystalline_of_supercuspidal_place
theorem crC_of (h : SpectralInputs) : CrC :=
  cRC h (descentOfInputs_holds h (kEY h) (uP h (kEY h)) (seed h.1)) qF bCQ pLC conjugateSelfDualPolarisation_holds₃ (crD_of h)
theorem cr0_of' (h : SpectralInputs) : AutomorphyLifting.CrystallineWeightZeroOddRank := crystalline_weightZero_of_cm (crC_of h)
end Crystallinity
