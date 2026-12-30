import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.PuncturedCurveOfUniversalCover

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes

variable {p : ℕ} [hp : Fact p.Prime]

theorem nodalLocalLaw₂ : NodalLocalLaw p := by
  intro Γ E _ _ _ _ _ _ π g a b ε h node hε
  obtain ⟨k, G, pos, good, rigid, -, -, isOpen, -, curves⟩ :=
    AbsoluteGrothendieck.NodalSurfaceGroup.nodalTheoremClosed_holds_atEveryPrime p hp.out.two_le Γ E π g a b ε h node hε
  exact ⟨k, G, pos, good, rigid, isOpen, curves⟩

theorem nodeGivesGraphOfPuncturedCurves (framed : Dyadic.Weights.WeilIsFramed p) : NodeGivesGraphOfPuncturedCurves₂ p :=
  locally_graph_of_punctured_curves_of_nodalLocalLaw nodalLocalLaw₂ (Graph.exists_puncturedCurve_of_isCover p) framed

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
