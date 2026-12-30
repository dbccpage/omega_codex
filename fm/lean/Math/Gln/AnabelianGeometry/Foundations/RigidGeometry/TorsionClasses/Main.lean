import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.MainOfFiniteness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness

namespace PadicSections.G.LocalCurveModels

theorem torsionClasses_of_weilBound (hN1 : N1) (hW1 : W1) (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) : D2 :=
  torsionClasses_of_picTorsionFinite hN1 hW1 PadicSections.K.ClTorC_fin h1 h2 hCn

end PadicSections.G.LocalCurveModels
