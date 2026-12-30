import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.RadiusOne
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Finiteness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Moving
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem torsionClasses_of_picTorsionFinite (hN1 : N1) (hW1 : W1) (hFin : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) : D2 :=
  torsionClasses_of_clauses (torsionClassesFiniteness_of_image_of_finite hN1 (radiusOneTorsionInImage_of_weilBound hN1 hW1) (primePowerTorsionFinite_of_picTorsionFinite hFin)) (torsionClassesCoprimeVanishing_holds hN1)
    (torsionClassesMoving_of_discPointJoinedOffSet (discPointJoinedOffSet_of_modelConstants hM1 hM2 hCn))

end PadicSections.G.LocalCurveModels
