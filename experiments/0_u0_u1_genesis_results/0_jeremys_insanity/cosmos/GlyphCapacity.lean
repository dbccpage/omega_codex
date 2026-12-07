/-
Numeric skeleton for the glyph-accountant note and the F5 correction.
These Nat facts are not Stage.glyphCount, HasCapacity, carrierCard,
mu1, or the pow2 backlog. The bijection argument stays in the note.
AuthorityEffect: None.
-/

namespace GlyphCapacity

theorem classLen1 : 2 ^ 1 < 3 := by decide

theorem classLen2 : 2 ^ 2 = 4 ∧ 4 ≥ 3 := by decide

theorem classUnaryExternal : [1, 2, 3].length = 3 := by decide

theorem f5Edgeless : 1 < 2 := by decide

theorem f5TwoEdges : 2 ≤ 2 ∧ 2 < 4 := by decide

end GlyphCapacity

#print axioms GlyphCapacity.classLen1
#print axioms GlyphCapacity.classLen2
#print axioms GlyphCapacity.classUnaryExternal
#print axioms GlyphCapacity.f5Edgeless
#print axioms GlyphCapacity.f5TwoEdges
