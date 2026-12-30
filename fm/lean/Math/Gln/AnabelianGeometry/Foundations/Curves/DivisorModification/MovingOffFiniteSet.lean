import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.ReducedPartStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem divisorMovingLemma_holds (p : ℕ) : DivisorMovingLemma p := by
  intro k F _ _ _ hS g _ D Z
  obtain ⟨hk, -, -, -, hF⟩ := hS
  obtain ⟨h, E, hh, hE, hZ⟩ := PadicSections.K.moving_lemma_curve k F hF D Z
  refine ⟨D + E, ?_, hZ⟩
  have : D - (D + E) = -E := by abel
  rw [this]
  exact (Prin k F).neg_mem ⟨h, hh, hE⟩

theorem divisorMovingLemma_of_generalReducedMember (p : ℕ) (_h4 : GeneralReducedMember p) : DivisorMovingLemma p := divisorMovingLemma_holds p

end G
end PadicSections
