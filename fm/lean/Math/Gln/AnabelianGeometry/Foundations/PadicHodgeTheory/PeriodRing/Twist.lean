import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.TwistTendsToOne
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.TwistSecondHalf
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Assembly
noncomputable section
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B3_of (h1 : B1) (h2 : B2) (g0 : G0) : B3 := B3_of_parts (B3e_of h1 h2) (B3c_of h1 h2 g0)
end PadicSections.G.HilbertFormsHodgeTate
