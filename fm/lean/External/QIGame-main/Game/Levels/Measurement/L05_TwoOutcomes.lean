import Game.Levels.Measurement.L04_Plus

World "Measurement"
Level 5
Title "A measurement with two outcomes"

Introduction "
A projective measurement with two outcomes is described by a projector $P$ and its
complement $Q$, with $P + Q = 1$. A projector is Hermitian, $P^\\dagger = P$, and equal to its own
square. The Born rule gives the outcome of $P$ the weight $\\langle\\psi|P|\\psi\\rangle$.

Two things are to be shown. If $P$ is a projector, the weight is the squared norm of the
projected state $P\\psi$. And the weights of the two outcomes add up to the squared norm
of $\\psi$, which is one for a normalised state. The second needs only $P + Q = 1$, so the
statement asks for the two properties of a projector only in its first half, where they
stand before the arrows.

An operator in the left slot moves to the right slot as its adjoint,

`inner_mulVec_left : ⟪A *ᵥ u, v⟫ = ⟪u, Aᴴ *ᵥ v⟫`,

and a sum of operators acts term by term,

`add_mulVec : (A + B) *ᵥ u = A *ᵥ u + B *ᵥ u`.
"

namespace QI

/-- For a projector the Born weight is the squared norm of the projected state; and when $P + Q = 1$ the weights of the two outcomes add up to the squared norm of the state. -/
Statement two_outcomes {n : Nat} (P Q : Mat n) (ψ : Vec n) (h : P + Q = 1) :
    (Pᴴ = P → P * P = P → ⟪P *ᵥ ψ, P *ᵥ ψ⟫ = ⟪ψ, P *ᵥ ψ⟫)
      ∧ ⟪ψ, P *ᵥ ψ⟫ + ⟪ψ, Q *ᵥ ψ⟫ = ⟪ψ, ψ⟫ := by
  constructor
  intro hP hPP
  Hint "Move the `P` in the left slot to the right slot with `inner_mulVec_left`. It arrives as `Pᴴ`, which is `P` by `{hP}`. Then the two projectors combine into `P * P`, which is `P` by `{hPP}`."
  Hint (hidden := true) "Type `rw [inner_mulVec_left, {hP}, mulVec_mulVec, {hPP}]`."
  Branch
    rw [inner_mulVec_left]
    Hint "The next rule is `{hP}`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [{hP}]`."
    rw [hP]
    Hint "The next rule is `mulVec_mulVec`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [mulVec_mulVec]`."
    rw [mulVec_mulVec]
    Hint "The next rule is `{hPP}`, the last of this step."
    Hint (hidden := true) "Type `rw [{hPP}]`."
    rw [hPP]
  rw [inner_mulVec_left, hP, mulVec_mulVec, hPP]
  Hint "Second half. Go backwards: join the two overlaps into one, with the rule for a sum in the right slot read from right to left; then the two operators into one with `← add_mulVec`; and use `h`."
  Hint (hidden := true) "Type `rw [← inner_add_right, ← add_mulVec, h]`."
  Branch
    rw [← inner_add_right]
    Hint "The next rule is `← add_mulVec`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [← add_mulVec]`."
    rw [← add_mulVec]
    Hint "The next rule is `h`, the last of this step."
    Hint (hidden := true) "Type `rw [h]`."
    rw [h]
  rw [← inner_add_right, ← add_mulVec, h]
  tidy

end QI

Conclusion "The first half belongs to the projection postulate: for a projective measurement on a normalised state, whenever the outcome of $P$ occurs, so that $P\\psi$ is not zero, the state afterwards is $P\\psi$ divided by its norm, and the square of that norm is the Born weight. The game states this in words and does not form the normalised vector. The second half says that the two weights add up to one. For a projective measurement they are the probabilities of the two outcomes, which therefore exhaust the possibilities. The identity itself uses only $P + Q = 1$."

NewTheorem QI.inner_mulVec_left QI.add_mulVec QI.ketp_norm

open QI
