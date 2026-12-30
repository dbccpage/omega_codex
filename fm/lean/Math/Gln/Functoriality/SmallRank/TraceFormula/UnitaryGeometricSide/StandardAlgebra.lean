import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedOrbitalIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.Properness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.StandardFrame
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LefschetzNumber
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.FrameExistence
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
open NumberField
namespace UnitaryTraceFormula
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
theorem geoAt0 : GeoAt (A0 E n) := geo UnitaryBaseChange.eulerPoincare_lefschetz_one UnitaryBaseChange.soft E _ _ (A0 E n) n.succ_pos
theorem standardAlgebra_proper_and_finite : UnitaryBaseChange.EllipticOrbitsProperAt (A0 E n) ∧ UnitaryBaseChange.FinAt (A0 E n) :=
  let ⟨_, q, _⟩ := fR0.1 E n
  properness_holds SimpleTraceFormula.soft UnitaryBaseChange.soft E _ _ (A0 E n) q n.succ_pos
end UnitaryTraceFormula
