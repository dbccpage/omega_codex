import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ReductionToPositiveSums
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.FromParts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.Existence
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem disc_points_class_map_of_positive_relation (hW1 : W1) (hN : N1) (hX1 : X1) (hF : FunctionOfPositiveRelation) : DiscPointsClassMap :=
  disc_points_class_map_of hW1 hN (tilt_disc_places_holds hX1) (principal_of_relation_of hW1 hN (principalOfPositiveRelation_of_function hN hF))
end PadicSections.G.LocalCurveModels
