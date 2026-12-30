import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointPairField.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.PointPairField.Existence

noncomputable section

namespace PadicSections.G.OrbitCorrespondenceProof

open PadicSections.G.OrbitCorrespondence PadicSections.G.PointPairField

theorem orbitReductionCorrespondence_of (hN : OrbitReductionPushPull) : OrbitReductionCorrespondence :=
  PadicSections.G.OrbitCorrespondenceFromField.orbitReductionCorrespondence_of_FN PadicSections.G.PointPairFieldExistence.existsPointPairField_of hN

end PadicSections.G.OrbitCorrespondenceProof
