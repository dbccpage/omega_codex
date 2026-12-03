import Analysis.CircleDomains.Topology.FiniteJordanModelInput
import Analysis.CircleDomains.Uniformization.ConstructedFiniteModels
import Analysis.CircleDomains.Rigidity.PrincipalScalarSolverProof
import Analysis.CircleDomains.Rigidity.PrincipalRealBeltramiProof
import Analysis.CircleDomains.Uniformization.SmoothMetricUniformizationProof
import Analysis.CircleDomains.Topology.PlanarSchoenfliesProof
import Analysis.CircleDomains.Probability.MeasureImageDualityProof
import Analysis.CircleDomains.Topology.FiniteCircleGreenProof
import Analysis.CircleDomains.Selection.ConditionalKoebe
import Analysis.CircleDomains.Rigidity.ConditionalRigidity
import Analysis.CircleDomains.Uniformization.HurwitzUnivalentProof
import Analysis.CircleDomains.Uniformization.MontelProof
import Analysis.CircleDomains.Probability.AnalyticFiniteMeasurability
import Analysis.CircleDomains.Topology.PathSelectionProof
import Analysis.CircleDomains.Sobolev.SardProof
import Analysis.CircleDomains.Probability.ProbabilityImageLifting
import Analysis.CircleDomains.Topology.PlanarMaximalProof
import Analysis.CircleDomains.Probability.StandardBorelProbabilityProof
import Analysis.CircleDomains.Probability.PolishProbabilityProof
import Analysis.CircleDomains.Sobolev.LipschitzCoareaProof
import Analysis.CircleDomains.Sobolev.WeightedPlanarCoareaProof
import Analysis.CircleDomains.Topology.SimpleArcsProof
import Analysis.CircleDomains.Sobolev.SobolevCoareaProof
import Analysis.CircleDomains.Sobolev.ExteriorCoefficientAreaProof
import Analysis.CircleDomains.Topology.RegularJordanCollarProof
import Analysis.CircleDomains.Topology.CrosscutSeparationProof
import Analysis.CircleDomains.Topology.DiskCrossingProof

namespace OAI

/-! Circle-domain uniformization from finite Jordan models constructed by invariant
Beltrami reflection, and rigidity under conformal removability. -/
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
attribute [local instance] sphereMetric sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]

theorem koebeCircleDomainConjecture_of_finite_circle_uniformization
    (hfinite : FiniteCircleUniformization)
    : KoebeCircleDomainConjecture := by
  have hsch : PlanarSchoenflies := planarSchoenflies
  have hcompact : SmoothCompactMetricSphereUniformization := smoothCompactMetricSphereUniformization
  exact koebeCircleDomainConjecture_of_constructed_quotient (unitDiskAlternatingContinua hsch) planarLipschitzFiberCoarea weightedPlanarScalarCoarea finiteTorusAnalyticMeasurability
    smoothPlanarSard hsch (unitDiskCrosscutSeparation hsch) (smoothRegularJordanCollars unorientedFiniteCircleGreenFormula) borelPathRelationSelection unorientedFiniteCircleGreenFormula (exteriorCoefficientAreaTheorem hsch unorientedFiniteCircleGreenFormula) hcompact (finiteCircleUniformization_jordanModels hfinite) montelExhaustion
    hurwitzUnivalentLimit hurwitzZeroFreeLimit (by
      intro C hC hLC
      let : CompactSpace C := isCompact_iff_compactSpace.mp hC
      let : LocallyConnectedSpace C := hLC
      exact hasSimpleArcsInConnectedOpens_compact_metric C) (by intros; exact standardBorelProbabilityLaws _) (polishProbabilityLaws _) (by intros; exact measureImageDuality _ _) (by intros; exact measurePlanLifting _ _)


theorem koebeCircleDomainConjecture_of_remaining_published_inputs
    (_hmoore : MooreSphereDecomposition) (hfinite : FiniteCircleUniformization) :
    KoebeCircleDomainConjecture :=
  koebeCircleDomainConjecture_of_finite_circle_uniformization hfinite

theorem circleDomainRemovabilityRigidity_of_remaining_published_inputs
    (hfinite : FiniteCircleUniformization)
    : CircleDomainRemovabilityRigidity := by
  have hsch : PlanarSchoenflies := planarSchoenflies
  have hcompact : SmoothCompactMetricSphereUniformization := smoothCompactMetricSphereUniformization
  exact circleDomainRemovabilityRigidity_of_scalar_solver planarMaximalL2 principalConductivityScalarSolver principalRealBeltrami planarSobolevCoarea (unitDiskAlternatingContinua hsch)
    planarLipschitzFiberCoarea weightedPlanarScalarCoarea finiteTorusAnalyticMeasurability smoothPlanarSard hsch (unitDiskCrosscutSeparation hsch) (smoothRegularJordanCollars unorientedFiniteCircleGreenFormula) borelPathRelationSelection unorientedFiniteCircleGreenFormula (exteriorCoefficientAreaTheorem hsch unorientedFiniteCircleGreenFormula) hcompact (finiteCircleUniformization_jordanModels hfinite)
    montelExhaustion hurwitzUnivalentLimit hurwitzZeroFreeLimit (by
      intro C hC hLC
      let : CompactSpace C := isCompact_iff_compactSpace.mp hC
      let : LocallyConnectedSpace C := hLC
      exact hasSimpleArcsInConnectedOpens_compact_metric C) (by intros; exact standardBorelProbabilityLaws _) (polishProbabilityLaws _) (by intros; exact measureImageDuality _ _) (by intros; exact measurePlanLifting _ _) (exteriorOmittedAreaTheorem hsch unorientedFiniteCircleGreenFormula)

omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem koebeCircleDomainConjecture
    : KoebeCircleDomainConjecture := by
  let : MeasurableSpace C(PathTime, Sphere) := borel _
  let : BorelSpace C(PathTime, Sphere) := ⟨rfl⟩
  have hsch : PlanarSchoenflies := planarSchoenflies
  have hcompact : SmoothCompactMetricSphereUniformization := smoothCompactMetricSphereUniformization
  exact koebeCircleDomainConjecture_of_constructed_quotient (unitDiskAlternatingContinua hsch) planarLipschitzFiberCoarea weightedPlanarScalarCoarea finiteTorusAnalyticMeasurability
    smoothPlanarSard hsch (unitDiskCrosscutSeparation hsch) (smoothRegularJordanCollars unorientedFiniteCircleGreenFormula) borelPathRelationSelection unorientedFiniteCircleGreenFormula (exteriorCoefficientAreaTheorem hsch unorientedFiniteCircleGreenFormula) hcompact finiteJordanModelUniformization montelExhaustion
    hurwitzUnivalentLimit hurwitzZeroFreeLimit (by
      intro C hC hLC
      let : CompactSpace C := isCompact_iff_compactSpace.mp hC
      let : LocallyConnectedSpace C := hLC
      exact hasSimpleArcsInConnectedOpens_compact_metric C) (by intros; exact standardBorelProbabilityLaws _) (polishProbabilityLaws _) (by intros; exact measureImageDuality _ _) (by intros; exact measurePlanLifting _ _)


/- The full published finite-circle existence statement follows from
 the unconditional Koebe theorem; the proof above only used the constructed
 finite Jordan models. -/
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem finiteCircleUniformization : FiniteCircleUniformization := by
  intro U hU hconn _ _
  exact koebeCircleDomainConjecture U hU hconn

omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
theorem circleDomainRemovabilityRigidity : CircleDomainRemovabilityRigidity := by
  let : MeasurableSpace C(PathTime, Sphere) := borel _
  let : BorelSpace C(PathTime, Sphere) := ⟨rfl⟩
  exact circleDomainRemovabilityRigidity_of_remaining_published_inputs finiteCircleUniformization

end CircleDomainRigidity

end

end OAI
