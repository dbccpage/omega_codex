import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TrivialRepresentation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tateBoundTrivialRep_of_two_le_atEveryPrime (hp3 : 2 ≤ p) : tateBoundTrivialRep p := by
  intro H' hH'
  obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.PadicGaloisTowers.Top.latticeTateCondition_rankOneTateTwistBase_atEveryPrime p hp3 H' hH'
  refine ⟨cT, fun ν o ε hε => ?_⟩
  exact hcT ν o (Subfield.mem_top o) ε (fun σ _ hχ => hε σ σ.2 hχ)

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
