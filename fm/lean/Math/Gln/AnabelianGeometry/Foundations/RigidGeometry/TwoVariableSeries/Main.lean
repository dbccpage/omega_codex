import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.SystemDivisors
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.DiscCentres
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.Main
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.SeriesDescription
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.Main
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.Main

namespace PadicSections.G.LocalCurveModels.Q

theorem patching_of_localCurveModel_hypotheses (N1 : PadicSections.G.LocalCurveModels.N1) (N3 : PadicSections.G.LocalCurveModels.N3) (L1 : PadicSections.G.LocalCurveModels.L1)
    (L3 : PadicSections.G.LocalCurveModels.L3) (PA : PadicSections.G.LocalCurveModels.ModelPatchingStatement) (W1 : PadicSections.G.LocalCurveModels.W1) : PadicSections.G.LocalCurveModels.Patching₃ :=
  PT_of (Ga_of_unitFactorisation_of_idealsPointwise L3 (productPowerUnitFactorisation_holds N1 N3 L3) (productIdealsPointwise_holds L1))
    (de_of_pa_of_w1 PA W1)
    (twoVariableSeriesStatementTwo_holds N1 (DeX_holds PA W1) (divisionOffDiscs_holds PA))
    (sy_of_pa_of_l1_of_l3 PA L1 L3)
    (systemDivisors_of_seriesPoles riemannRochSpaceSeriesPoles_holds GdQ_holds)

end PadicSections.G.LocalCurveModels.Q
