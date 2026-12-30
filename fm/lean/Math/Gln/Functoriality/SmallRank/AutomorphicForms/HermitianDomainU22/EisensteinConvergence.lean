import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.BoundedHolomorphicLimits
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.EpsteinSummability
open NumberField
noncomputable section
namespace UniformisedCompactification
open EpsteinCosetSum
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem localSummableBound_of_epstein (h2 : EpsteinOrbitSummability₂ F) : EisensteinHermitianForm.TermsLocallySummableBound F := EisensteinHermitianForm.conv_of termGeGramDeterminant_holds h2 gramDeterminantMonotone_holds

theorem eisenstein_moderateGrowth_of_epstein (h2 : EpsteinOrbitSummability₂ F) (hG : EisensteinHermitianForm.PGrowth F) : EisensteinModerateGrowth₂ F := eisenstein_moderateGrowth_of_analytic (localSummableBound_of_epstein h2) hG

end UniformisedCompactification
