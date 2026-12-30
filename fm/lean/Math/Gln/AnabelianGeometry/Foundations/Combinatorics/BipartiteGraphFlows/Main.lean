import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
import Gln.AnabelianGeometry.Foundations.Combinatorics.BipartiteGraphFlows.IncidenceKernel
import Gln.AnabelianGeometry.Foundations.Combinatorics.BipartiteGraphFlows.Leaves

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels

theorem bipartiteGraphFlows_holds : GraphFlowStatement := by
  intro p _ E V V' _ _ _ a a'
  refine ⟨fun hc hne => PadicSections.G.BipartiteIncidenceKernel.part1 p a a' hc hne, fun hfl A _ s => ?_⟩
  have hL := PadicSections.G.BipartiteFlowLeaves.hasLeaf p a a' (fun s h1 h2 => hfl s h1 h2)
  refine ⟨?_, fun h1 h2 => PadicSections.G.BipartiteFlowLeaves.flow_eq_zero_of_hasLeaf a a' hL A s h1 h2⟩
  obtain ⟨c, c', h⟩ := PadicSections.G.BipartiteFlowLeaves.cut a a' hL A s
  exact ⟨c, c', funext fun e => h e⟩

end PadicSections.G.LocalCurveModels
