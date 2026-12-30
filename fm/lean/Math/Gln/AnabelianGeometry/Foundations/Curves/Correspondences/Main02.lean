import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.ReductionToMultiplicities
import Gln.AnabelianGeometry.Foundations.Curves.OrbitReduction.Multiplicities
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.Main

noncomputable section

namespace PadicSections.G.CorrespondenceExistence

open PadicSections.G.ZarhinThetaJacobians

theorem co_holds : JacobianMapsAreCorrespondences :=
  PadicSections.G.CorrespondenceFromCount.co_of_N (PadicSections.G.OrbitPushPullProof.orbitReductionPushPull_of PadicSections.G.PullbackOrbitCountProof.pullbackOrbitCount_holds)

end PadicSections.G.CorrespondenceExistence
