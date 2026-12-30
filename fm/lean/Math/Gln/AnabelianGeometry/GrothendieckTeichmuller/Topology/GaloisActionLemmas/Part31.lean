import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem turnsConjugateImplication_holds : turnsConjugateImplication := by
  intro hOn I _ A a g g' hg hg'
  obtain ⟨g0, -, h0⟩ := (hOn I).1 A a
  obtain ⟨c1, hc1, e1⟩ := (h0 g).1 hg
  obtain ⟨c2, hc2, e2⟩ := (h0 g').1 hg'
  have m1 := mem_Pi.1 hc1
  have m2 := mem_Pi.1 hc2
  refine ⟨c2 * c1⁻¹, P.mul m2 (P.inv m1), ?_⟩
  rw [e1, e2]
  group

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
