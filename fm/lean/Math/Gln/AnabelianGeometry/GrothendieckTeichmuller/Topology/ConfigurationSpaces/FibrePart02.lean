import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem completedFibration_of_fibration (hFib : Fib) (coveringThirdLemma : TcH) :
    FibC := by
  intro I _ a u v
  exact bijOn_profinitePathMap_comp_ker (PuncturedLineFamily.fib (ContinuousMap.id _) a) (tc _) (coveringThirdLemma I) _ (forgetConfiguration (sm I))
    (ContinuousMap.ext fun _ => rfl) u v ((hFib _ I (ContinuousMap.id _)).2 a u v)

end PadicSections.GrothendieckTeichmullerTheory.T
