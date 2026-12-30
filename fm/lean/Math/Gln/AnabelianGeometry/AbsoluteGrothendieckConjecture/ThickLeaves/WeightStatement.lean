import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Statements

namespace AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WeightOneOccurs : Prop := ∀ (X : Ctx p) (M : Mod X), (∃ c : Fin M.h → ℂ_[p], c ≠ 0 ∧ WtF p M.act 1 c) ∧
    ∀ b : ℕ, 1 ≤ b → (∃ c : Fin M.h → ℂ_[p], c ≠ 0 ∧ WtF p M.act (-(b : ℤ)) c) → 1 ≤ X.s (-(b : ℤ))

end
end AbsoluteGrothendieck.T0
