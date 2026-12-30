import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ValueAtPoint
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ValueAtCentre
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem tilt_disc_places_holds (hX1 : X1) : TiltDiscPlaces := tilt_disc_places_of hX1 value_at_disc_point_holds value_at_centre_holds
end PadicSections.G.LocalCurveModels
