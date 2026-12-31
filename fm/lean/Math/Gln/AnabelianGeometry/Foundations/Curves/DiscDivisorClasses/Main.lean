import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.DiscLemma
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.DivisorUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.Comparison
noncomputable section
namespace PadicSections.G.LocalCurveModels.Q
theorem twoVariableSeriesStatementTwo_holds (hN1 : N1) (hX : DeX) (hV : DivisionOffDiscs) : TwoVariableSeriesStatementTwo :=
  twoVariableSeriesStatementTwo_of_comparison (discPartDegreeAndClass_holds hN1) discDivisorUnique_holds (discDivisorComparison_of_division hX discDivisorUnique_holds hV)
end PadicSections.G.LocalCurveModels.Q
