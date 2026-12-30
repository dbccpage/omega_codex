import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Lifting
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.NormEstimateSecondHalf
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Assembly
noncomputable section
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem B4_of (h1 : B1) (h2 : B2) (h3 : B3) : B4 := B4_of_parts h1 h2 h3 B4s_of (B4q_of h1 h2)
end PadicSections.G.HilbertFormsHodgeTate
