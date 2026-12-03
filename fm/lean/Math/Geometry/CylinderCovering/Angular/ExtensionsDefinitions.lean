import Geometry.CylinderCovering.Angular.GeneralDefinitions
import Geometry.CylinderCovering.Angular.OrdinaryCapsDefinitions
import Geometry.CylinderCovering.Convexity.SquaredCapCoverDefinitions
import Geometry.CylinderCovering.Cartesian.CoverDefinitions
import Geometry.CylinderCovering.Angular.TableCoverDefinitions

namespace OAI

namespace CylinderCovering.AngularExtensions

def CoreStatement : Prop :=
  AngularGeneral.Statement ∧
  AngularOrdinaryCaps.OrdinaryCoverStatement ∧
  AngularCaps.SquaredCoverStatement ∧
  CartesianCoverStatement

def Statement : Prop := CoreStatement ∧ AngularTableCover.Statement

end CylinderCovering.AngularExtensions

end OAI
