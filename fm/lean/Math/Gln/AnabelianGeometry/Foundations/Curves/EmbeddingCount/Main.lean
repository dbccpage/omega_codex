import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.NormalClosure
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.OrbitComparison

namespace PadicSections.G.PullbackOrbitCountProof

open PadicSections.G.OrbitReductionCount

theorem pullbackOrbitCount_holds : PullbackOrbitCount :=
  PadicSections.G.PullbackOrbitCountReduction.pullbackOrbitCount_of PadicSections.G.NormalExtensionCount.coF_holds PadicSections.G.OrbitComparison.coX_of

end PadicSections.G.PullbackOrbitCountProof
