import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.PivotIndependence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscSeriesRing.RingStructure
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscSeriesRing.UnitCriterion
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.ConstantSystem
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.PoleOrders
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscIdempotents.CoefficientSubringLemmas
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.Line
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.KernelSubspace
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.DotProduct
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LinearSystems.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.FunctionValues
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.NonzeroCoefficient
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.SumOfLifts
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Point
noncomputable section
namespace PadicSections.G.LocalCurveModels.Q
theorem sy_of_pa_of_l1_of_l3 (hPA : PadicSections.G.LocalCurveModels.ModelPatchingStatement) (hL1 : PadicSections.G.LocalCurveModels.L1) (hL3 : PadicSections.G.LocalCurveModels.L3) : LinearSystemOverCurveStatement :=
  sy_of_spanningRows (SyQ_holds generatorsFreeConstantSystem_holds generatorSpanPoleBound_holds)
    (spanningRowsGeneric_holds (SyP_1_of hPA hL1) unit_of_ne_zero_on_every_disc (sectionModuleEquations_holds hL1 hL3) generatorsFreeConstantSystem_holds (SyP_3c_of (sectionModuleEquations_holds hL1 hL3))
      (SyP_3e_of (sectionModuleEquations_holds hL1 hL3)) SyP_4L_holds SyP_4R_holds SyP_4z_holds SyP_4b_holds (SyP_5_holds hPA hL1) linearSystem_first_property_holds
      LtL_SyR_Lm_holds LtL_SyR_o_holds LtL_SyR_fin_holds SyA_B1_holds SyA_B2_holds SyA_B3_holds disc_gluing_holds)
end PadicSections.G.LocalCurveModels.Q
