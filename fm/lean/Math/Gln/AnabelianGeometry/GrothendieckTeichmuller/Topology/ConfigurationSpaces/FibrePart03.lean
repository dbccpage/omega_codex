import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem discreteFibrationVariant_of_fibration_discrete (hFibD : FibD) (coveringThirdLemma : TcH) :
    DiscreteFibrationVariant := by
  intro I _ a u v
  exact bijOn_discretePathMap_comp_ker (PuncturedLineFamily.fib (ContinuousMap.id _) a) (tc _) (coveringThirdLemma I) _ (forgetConfiguration (sm I))
    (ContinuousMap.ext fun _ => rfl) u v ((hFibD _ I (ContinuousMap.id _)).2 a u v)

end PadicSections.GrothendieckTeichmullerTheory.T
