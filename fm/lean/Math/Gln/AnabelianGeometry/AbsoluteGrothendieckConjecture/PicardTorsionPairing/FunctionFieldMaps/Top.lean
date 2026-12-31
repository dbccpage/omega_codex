import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FunctionFieldMaps.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.KummerCovers.Existence
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.CurvePicardCorrespondences

theorem functionFieldMaps_lemma1 : TorsionPairingNondegenerate := by
  intro hN hW k _ _ l hl hk hv X x hx0 hx
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero (l : k) := ⟨hk⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  obtain ⟨f, hf⟩ := (divisorClass_eq_iff_isDiv_sub_of_rep (rep_nsmul₂ hD l) (show Rep (0 : J X) 0 from ⟨zero_mem _, rfl⟩)).1 hx
  rw [sub_zero] at hf
  obtain ⟨c⟩ := WildCyclicCovers.Cy.nonempty_cyclicCoverWithGenerator divisorClassRepresentation_holds hl.ne_zero (addOrderOf_eq_prime hx hx0) ⟨D, hD, hf⟩ hω
  obtain ⟨x', h1, h2⟩ := nd_core hN hW c.i hl.ne_zero hD hf c.pw c.deck (hv c.Y)
  exact ⟨x', ω, h1, h2, hω.ne_one hl.one_lt⟩

end AbsoluteGrothendieck.PicTorsionPairing
