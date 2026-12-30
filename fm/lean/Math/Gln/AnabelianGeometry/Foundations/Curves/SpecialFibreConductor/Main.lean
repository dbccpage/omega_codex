import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.FromFiniteness
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.FiniteOverLine
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Lemmas
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem specialFibreConductor_of_noDefect (hND : NoDefect₂) (hM1 : M1) : M3 :=
  specialFibreConductor_of_finite_of_span hM1 componentsFiniteOverLine_holds (reductionsSpanComponents_of_noDefect hND hM1)
end PadicSections.G.LocalCurveModels
