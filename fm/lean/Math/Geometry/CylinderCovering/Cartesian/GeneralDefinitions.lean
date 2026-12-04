import Geometry.CylinderCovering.Angular.GeneralDefinitions
import Geometry.CylinderCovering.Cartesian.CapsDefinitions

namespace OAI

noncomputable section
namespace CylinderCovering.CartesianCaps

def withCartesianCaps (τ η : ℝ) (D : AngularGeneral.Data) : AngularGeneral.Data :=
  { D with radius := fun _ => cap τ η }

end CylinderCovering.CartesianCaps

end

end OAI
