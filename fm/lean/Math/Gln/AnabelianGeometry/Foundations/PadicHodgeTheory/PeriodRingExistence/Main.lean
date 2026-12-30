import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.Reduction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.Construction

namespace PadicSections.G.HilbertFormsHodgeTate

theorem bmaxPeriodRingExistence_of (hTx : PadicSections.G.SectionDatumSenTheory.ExistsTilt₂) (hM1 : M1) : BmaxPeriodRingExistence :=
  bmaxPeriodRingExistence_of_core hTx hM1 PadicSections.G.PeriodRingConstruction.Core_of

end PadicSections.G.HilbertFormsHodgeTate
