import Geometry.CylinderCovering.Angular.ExtensionsDefinitions
import Geometry.CylinderCovering.Angular.GeneralTheorem
import Geometry.CylinderCovering.Angular.OrdinaryCover
import Geometry.CylinderCovering.Convexity.SquaredCapCover
import Geometry.CylinderCovering.Cartesian.Cover

namespace OAI

namespace CylinderCovering.AngularExtensions

theorem core : CoreStatement :=
  ⟨AngularGeneral.general_cap, AngularOrdinaryCaps.ordinary_covers,
    AngularCaps.squared_cap_cover, CartesianCaps.cartesian_cover⟩

end CylinderCovering.AngularExtensions

end OAI
