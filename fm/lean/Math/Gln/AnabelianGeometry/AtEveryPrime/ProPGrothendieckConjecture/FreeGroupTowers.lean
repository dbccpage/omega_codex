import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers


noncomputable section

namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)
variable (p : ℕ) [Fact p.Prime]

section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]

variable (G) in
def IsFreeProPOfRankAtLeastTwoAtEveryPrime (r : ℕ) : Prop := 2 ≤ p ∧ ProP p G ∧ 2 ≤ r ∧ ∃ e, FreeSys p (⊤ : Subgroup G) r e

end

end ProPGrothendieck.FreeGroupTowers
