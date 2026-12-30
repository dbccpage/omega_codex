import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Part02
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Conductor
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Part01
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Conditional
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem specialFibreConductor_of_finite_of_span (hM1 : M1) (hNf : ComponentsFiniteOverLine) (hSp : ReductionsSpanComponents) : M3 :=
  specialFibreConductor_of_finite_badPlaces hM1 (finitelyManyBadPlaces_of_conductor (conductorPolynomialExists_of_finite_of_span hM1 hNf hSp)) (goodPlaceSeparatedUniformizer_holds hM1) (conductorPolynomialExists_of_finite_of_span hM1 hNf hSp)
end PadicSections.G.LocalCurveModels
