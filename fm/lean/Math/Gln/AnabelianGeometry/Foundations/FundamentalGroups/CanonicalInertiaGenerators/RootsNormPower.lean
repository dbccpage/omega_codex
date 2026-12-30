import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.RootsOfUnityStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalInertiaGenerators.RootsNormPowerLemmas

noncomputable section

namespace PadicSections
namespace G

theorem normPowerCompatibleRoots_holds : NormPowerCompatibleRoots := by
  intro K _ _ l u g z hl hF hl0 hz
  exact compatibleRoots_pow_norm l u g z hl hF hl0 hz

end G
end PadicSections

end
