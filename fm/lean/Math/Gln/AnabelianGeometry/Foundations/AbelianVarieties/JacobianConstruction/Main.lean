import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Clauses
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.RationalPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.FrobeniusRootField

namespace PadicSections.G.ThetaVarieties

theorem jacOf_of : JacOf :=
  PadicSections.G.JacobianAssembly.jacOf_parts PadicSections.G.JacobianQuadraticHom.s4 PadicSections.G.JacobianThetaDegree.s5 PadicSections.G.JacobianFixedField.s5h
    PadicSections.G.JacobianFixedPoints.s6a PadicSections.G.JacobianFixedPoints.s6b PadicSections.G.JacobianThetaDegree.s6c PadicSections.G.JacobianGaloisPointSum.s6d
    PadicSections.G.JacobianFixedPoints.s8 PadicSections.G.JacobianThetaDegree.s9 PadicSections.G.JacobianThetaDegree.s11 PadicSections.G.FrobeniusPowerRootField.s12

end PadicSections.G.ThetaVarieties
