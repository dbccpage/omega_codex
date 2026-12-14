import Game.Levels.Probability.L07_ProbNonneg

World "Probability"
Level 8
Title "A probability is at most one"

Introduction "
In a measurement with two outcomes, $P + Q = 1$, the two weights of a normalised state add
up to one. The weight of `Q` is not negative, so the weight of `P` is at most one. The
rule for the last step is

`le_add_of_nonneg_right : 0 ≤ b → a ≤ a + b`.
"

namespace QI

/-- In a normalised state, the weight of one of two outcomes is at most one. -/
Statement prob_le_one {n : Nat} {P Q : Mat n} (ψ : Vec n) (h : P + Q = 1) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hn : ⟪ψ, ψ⟫ = 1) : ⟪ψ, P *ᵥ ψ⟫ ≤ 1 := by
  Hint (strict := true) (hidden := true) "First state that the two weights add up to one, `⟪ψ, P *ᵥ ψ⟫ + ⟪ψ, Q *ᵥ ψ⟫ = 1`, as a fact `e`."
  Hint (strict := true) (hidden := true) "Type `have e : ⟪ψ, P *ᵥ ψ⟫ + ⟪ψ, Q *ᵥ ψ⟫ = 1`."
  have e : ⟪ψ, P *ᵥ ψ⟫ + ⟪ψ, Q *ᵥ ψ⟫ = 1
  Hint "Combine the two inner products into one with `← inner_add_right` and the two actions into one with `← add_mulVec`. Then use `h`: the identity does nothing, and `ψ` is normalised."
  rw [← inner_add_right, ← add_mulVec, h, one_mulVec, hn]
  rw [← e]
  Hint "The goal has the form `a ≤ a + b`. It holds if `b` is not negative."
  Hint (hidden := true) "Type `apply le_add_of_nonneg_right`."
  apply le_add_of_nonneg_right
  Hint "The weight of `Q` is not negative by the last level. `apply prob_nonneg` leaves its two premises as goals."
  apply prob_nonneg
  exact hQ
  exact hQQ

end QI

Conclusion "With levels 5 and 7: in a normalised state, the weight that the Born rule gives to a Hermitian projector, one of two outcomes, is a real number between zero and one, and the two weights add up to one. They may now be called probabilities."

NewTheorem QI.le_add_of_nonneg_right QI.add_mulVec QI.prob_nonneg

open QI
