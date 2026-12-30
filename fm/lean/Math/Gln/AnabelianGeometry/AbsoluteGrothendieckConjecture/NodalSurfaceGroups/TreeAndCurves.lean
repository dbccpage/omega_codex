import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.Stabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.CircleWithSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.Nodes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.NodeGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.TreeActionPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.Rigidity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.VertexCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.Marking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.FlagExponentHomology

namespace AbsoluteGrothendieck.NodalSurfaceGroup
variable (p : ℕ) [Fact p.Prime]

theorem nodal_malnormality : Mal_Cut p := malnormal_main p
theorem nodal_nodes_theorem : Nodes_Cut p := NodalGraphOfGroups.nodes_main p
theorem nodalSurfaceGroup_Pre : Pre_Cut p := NodalGraphOfGroups.pre_main p
theorem nodal_presentation_theorem : Pres_Cut p := NodalGraphOfGroups.pres_main p
theorem nodal_marking_theorem : Mark_Cut p := HeisenbergCochains.mark_main p
theorem nodal_link_theorem : Link_Cut p := HeisenbergCochains.link_main p
theorem nodal_rigidity_theorem : Rig_Cut p := Fn.rig_main p
theorem nodal_tree_functoriality : ClosedSurfaceGroupFunctoriality p := Fn.closedSurfaceGroupFunctoriality_holds p
theorem nodal_vertex_curves_theorem : Crv_Cut p := Fn.vertex_curves_holds p
theorem treeFunctorialityCommonUnit_holds : TreeFunctorialityCommonUnit p := as_fun (nodal_tree_functoriality p)
theorem nodal_stabiliser_theorem : Stab_Cut p := as_stab (nodal_rigidity_theorem p) (treeFunctorialityCommonUnit_holds p) (nodal_link_theorem p)
theorem treeWithCharacterAction_holds : TreeWithCharacterAction p := as_tree (nodal_nodes_theorem p) (nodalSurfaceGroup_Pre p) (nodal_presentation_theorem p) (nodal_marking_theorem p) (nodal_rigidity_theorem p)
  (treeFunctorialityCommonUnit_holds p) (nodal_link_theorem p)
theorem vertexStabilisersAreCurveGroups_holds : VertexStabilisersAreCurveGroups p := vertexStabilisersAreCurveGroups_of_stabilisers (nodal_stabiliser_theorem p) (nodal_vertex_curves_theorem p)
theorem nodalTheoremClosed_holds : NodalTheoremClosed p := nodalTheoremClosed_of_tree (treeWithCharacterAction_holds p) (nodal_stabiliser_theorem p) (vertexStabilisersAreCurveGroups_holds p)

end AbsoluteGrothendieck.NodalSurfaceGroup
