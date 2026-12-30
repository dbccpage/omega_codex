import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.RepresentationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TrivialRepresentation

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem tate_bound_of_indicator_identity (hI : ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → indicatorSumIdentity p) :
    AbsoluteGrothendieck.MultivariableSenOperator.Stmt.TateBoundEveryLattice := by
  intro p _ hp3 S hchi hι H hH r ρ hρ _
  obtain ⟨cT, hcT⟩ := tateBoundForRep_of_trivialRep_of_identity (tateBoundTrivialRep_of_three_le hp3) (hI p hp3) H hH r ρ hρ
  refine ⟨cT, fun ν o _ ε hε => hcT ν o ε fun σ hv hχ => ?_⟩
  have h := hε σ hv (by rw [hchi]; exact hχ)
  rwa [hchi, hι] at h

end AbsoluteGrothendieck.MultivariableSenOperator.TA
