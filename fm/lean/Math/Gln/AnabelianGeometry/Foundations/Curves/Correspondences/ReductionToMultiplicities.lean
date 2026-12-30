import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.ReductionToPointDifferences
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.PointDifference
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.EffectivePart
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.DecompositionTheorem
import Gln.AnabelianGeometry.Foundations.Curves.PointPairField.Main

noncomputable section

open Classical

namespace PadicSections.G.CorrespondenceFromCount

open PadicSections.G.ZarhinThetaJacobians

theorem co_of_N (hN : PadicSections.G.PointPairField.OrbitReductionPushPull) : JacobianMapsAreCorrespondences :=
  co_of (PadicSections.G.PointDifference.coP_of4
    (PadicSections.G.CorrespondenceCoreFromOrbits.coCore2_of PadicSections.G.OrbitDecompositionProof.coDec_of (PadicSections.G.OrbitCorrespondenceProof.orbitReductionCorrespondence_of hN)))

end PadicSections.G.CorrespondenceFromCount
