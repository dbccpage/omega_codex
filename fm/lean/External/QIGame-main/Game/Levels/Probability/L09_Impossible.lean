import Game.Levels.Probability.L08_AtMostOne

World "Probability"
Level 9
Title "An impossible outcome"

Introduction "
Only the zero vector has length zero,

`inner_self_eq_zero : ⟪u, u⟫ = 0 → u = 0`.

Suppose the outcome $Q$ never occurs in the state $\\psi$: its weight is zero. Then $Q\\psi$
has length zero, so it is the zero vector. From $(P + Q)\\psi = \\psi$ then only $P\\psi = \\psi$
remains.
"

namespace QI

/-- If one of two outcomes has weight zero, the projector of the other leaves the vector unchanged. -/
Statement certain_outcome {n : Nat} {P Q : Mat n} (ψ : Vec n) (h : P + Q = 1) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hq : ⟪ψ, Q *ᵥ ψ⟫ = 0) : P *ᵥ ψ = ψ := by
  Hint (strict := true) (hidden := true) "First show that `Q` sends the vector to zero. State `Q *ᵥ ψ = 0` as a fact `h0`."
  Hint (strict := true) (hidden := true) "Type `have h0 : Q *ᵥ ψ = 0`."
  have h0 : Q *ᵥ ψ = 0
  Hint "A vector is zero if its length is zero."
  Hint (hidden := true) "Type `apply inner_self_eq_zero`."
  apply inner_self_eq_zero
  rw [inner_mulVec_left, hQ, mulVec_mulVec, hQQ]
  exact hq
  Hint (strict := true) (hidden := true) "Now state what `P + Q = 1` says about `ψ`, namely `(P + Q) *ᵥ ψ = ψ`, as a fact `e`."
  Hint (strict := true) (hidden := true) "Type `have e : (P + Q) *ᵥ ψ = ψ`."
  have e : (P + Q) *ᵥ ψ = ψ
  rw [h, one_mulVec]
  Hint "In `{e}`, let the sum act term by term with `add_mulVec`, use `{h0}`, and remove the `+ 0` with `add_zero`."
  Hint (hidden := true) "Type `rw [add_mulVec, {h0}, add_zero] at {e}`."
  Branch
    rw [add_mulVec] at e
    Hint "The next rule is `{h0}`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [{h0}] at {e}`."
    rw [h0] at e
    Hint "The next rule is `add_zero`, the last of this step."
    Hint (hidden := true) "Type `rw [add_zero] at {e}`."
    rw [add_zero] at e
  rw [add_mulVec, h0, add_zero] at e
  exact e

end QI

Conclusion "For a normalised vector, $P\\psi = \\psi$ gives the outcome $P$ the weight $\\langle \\psi|\\psi\\rangle = 1$: the outcome is certain. An ideal projective measurement, which leaves $P\\psi$ behind, then does not change the state."

NewTheorem QI.inner_self_eq_zero QI.add_zero QI.prob_le_one

open QI
