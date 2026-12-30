import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NodalGraph.Main

namespace ProPGrothendieck.MarkedSurfaceGroups
theorem levelEdges_of_nodalCurveReduction (h : LocalGraphExists) : CurveOrEdgesDichotomy := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r a1 a2 a3 a4 a5 a6 a7 a8 g n a b x b1 b2 b3 b4
  exact (h p Q E j κ r a1 a2 a3 a4 a5 a6 a7 a8 g n a b x b1 b2 b3 b4).imp_right fun ⟨k, G, _, _, _, u, _⟩ => ⟨k, G.c, u⟩
theorem lp_holds : CurveOrEdgesDichotomy := levelEdges_of_nodalCurveReduction nodalCurveReduction_holds₄
end ProPGrothendieck.MarkedSurfaceGroups
