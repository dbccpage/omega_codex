import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.IntermediateStatements

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem identityOfEquivariantVectors_holds : identityOfEquivariantVectors p := by
  intro Gs B _ a lam q hq _ hsum τ _
  simp_rw [← hq]
  exact hsum (τ • a)

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
