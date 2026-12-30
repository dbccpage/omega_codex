import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.TraceData
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.CartesianAtPoint
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.BarComplex
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.FiniteSubSums
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.CartesianArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.IntervalFibresAcyclic
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Cube
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.PushForward
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.SheafCohomologyTheory
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.CupProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.BarComplexPushforward
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.TraceMap
import Gln.Functoriality.SmallRank.Topology.EuclideanSpace.ConvexCell
import Gln.Functoriality.SmallRank.Topology.EuclideanSpace.InvarianceOfDomain
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open BarChainComplex BarCohomologyComparison TopMain
theorem mainCond
    (hTr : ∀ (Λ : Type) [Field Λ] (p : ℕ) [Coef Λ p 1] (G D : Type) [Group G] [TopologicalSpace D] [MulAction G D]
      (n : ℕ) (h : Hy Λ G D n), StHcTr h)
    : Main := by
  refine main (fun Λ _ p _ G D _ _ _ => ?_) (fun Λ _ p _ G D _ _ _ => finiteEtaleProjectionFormula_holds Λ G D)
    (fun Λ _ p _ G D _ _ _ => existsTraceData_holds Λ p 1 G D)
  have hIota : StIota Λ := stIota (topologicalProperBaseChange_holds Λ) (comparison_at_points_holds Λ)
  have hSum : StSum Λ := stSum (comparison_at_points_holds Λ)
  have hCharacterProjectionTrace : StProj Λ := stProj Λ (topologicalProperBaseChange_holds Λ) (calcH0 Λ) (cohomological_dim_zero_holds Λ) (cohDimEuclideanSubspace_holds Λ) (mayer_vietoris_holds Λ) (tautness_holds Λ)
  have hCube : StCube Λ := stCube Λ hCharacterProjectionTrace (stRes Λ) (stGermEx Λ) (calcCP Λ) (comparison_at_points_holds Λ) (topologicalProperBaseChange_holds Λ) hSum (cohomological_dim_zero_holds Λ)
  have hHtp : HomotopyInvariance Λ := stHtp hCharacterProjectionTrace (stRes Λ) (stGerm Λ) (comparison_at_points_holds Λ)
  exact stHc Λ p G D stHomeo stPtsMap stFun (calcEx Λ) (calcAll Λ (comparisonProjectiveLine_holds Λ (p ^ 1))) (comparison_at_points_holds Λ) (stPt Λ)
    (UniformisedCompactification.AbstractCohomologySyzygies.resolutionComputesCohomology_of_stCP Λ (calcCP Λ)) hIota hSum (stOri hIota (stModel Λ hCube hIota) hHtp) (stBar2 Λ (stGermEx Λ) hSum)
    (fun n h => UniformisedCompactification.CompactSupportPullback.stHcPull h) (hTr Λ p G D) (fun n h => stHcCup h)
end UniformisedCohomology
end
end
section
namespace UniformisedCohomology
theorem mainThm : Main := mainCond fun _ _ _ _ _ _ _ _ _ _ h => UniformisedCompactification.CoverTraceComparison.stHcTr h
theorem invDomThm : InvDom := invDom
theorem convexCellThm : ConvexCell := convexCell
end UniformisedCohomology
end
