import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.OrderPart03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

theorem LaminarSiblingOrder.main : WindingAndOrder.LaminarListOrders := by
  intro I _ L hL
  refine ⟨?_, fun u => LaminarSiblingOrder.exists_order_intervals_with_max I L hL u, fun A hA => LaminarSiblingOrder.rp L hL A hA⟩
  by_cases hI : Nonempty I
  · obtain ⟨u⟩ := hI
    obtain ⟨o, ho, _⟩ := LaminarSiblingOrder.exists_order_intervals_with_max I L hL u
    exact ⟨o, ho⟩
  · have : IsEmpty I := not_nonempty_iff.1 hI
    exact ⟨⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩, fun A _ i => isEmptyElim i⟩

end PadicSections.GrothendieckTeichmullerTheory
