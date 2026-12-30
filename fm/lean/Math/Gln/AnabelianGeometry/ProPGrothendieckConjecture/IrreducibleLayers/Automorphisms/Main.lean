import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements

namespace ProPGrothendieck.IR

theorem arithmeticActionCriterion_of (f1 : F1) (f4 : F4) : ArithmeticActionCriterion := by
  intro p _ hp k _ _ K _ hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g a b h9 h10
  have u := f1 p hp k K hK Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b h9 h10
  have v := f4 p hp k K hK Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b h9 h10
  exact ⟨fun h => ⟨u h.1 h.2, v.1 h.2⟩, fun h => ⟨(v.2 h.1).1, (v.2 h.1).2 h.2⟩⟩

end ProPGrothendieck.IR
