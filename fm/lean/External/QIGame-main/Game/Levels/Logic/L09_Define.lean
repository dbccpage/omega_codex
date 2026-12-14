import Game.Levels.Logic.L08_Cases

World "Logic"
Level 9
Title "Define an inverse"

Introduction "
So far every object was handed to you. In this level you choose it.

`Inverse A` is the type of inverses of $A$: an operator $B$ together with proofs of
$BA = 1$ and $AB = 1$. The goal is to give an inverse of `X * Z`. The tactic `use`
proposes the operator. Lean then looks for the two proofs among your assumptions, and
asks you for those it does not find.

The last level tells you which operator to propose, `Z * X`, and it proves both equations
at once:

`inv_mul : A * A = 1 ∧ B * B = 1 → B * A * (A * B) = 1 ∧ A * B * (B * A) = 1`

So prepare before you propose. With `have`, as in level 2, state the conclusion of `inv_mul`
for $X$ and $Z$ as one claim `h`: the two equations in the same order, joined by `∧`. Type
`∧` as `\\and`, or click it in the Symbols tab of the inventory. Lean asks you to prove
the claim first, and then returns to the goal with `h` among your assumptions. Prove the
claim from `inv_mul`, take it apart with `cases`, and then propose the operator. When
several goals are open, you work on the first.

You may also begin with `use Z * X`. Lean then asks for the two equations one after the
other, and each can be proved by rewriting, as in the last level.

A proposal of the right type that is not an inverse is not rejected at once. It leaves
you with equations you cannot prove.
"

namespace QI

noncomputable section

/-- An inverse of $XZ$. -/
Statement invXZ : Inverse (X * Z) := by
  Branch
    use Z * X
    Hint "You proposed the operator first, so Lean asks for the two equations. The first is `Z * X * (X * Z) = 1`. As in the last level, bring the two factors of `X` together."
    Hint (hidden := true) "Type `rw [mul_assoc, ← mul_assoc X]`."
    Branch
      rw [mul_assoc]
      Hint (hidden := true) "Go on with `← mul_assoc X`. Type `rw [← mul_assoc X]`."
      rw [← mul_assoc X]
    rw [mul_assoc, ← mul_assoc X]
    Hint (hidden := true) "Simplify `X * X`, remove the factor `1`, and simplify `Z * Z`. Type `rw [X_sq, one_mul, Z_sq]`."
    Branch
      rw [X_sq]
      Hint (hidden := true) "Go on with `one_mul`. Type `rw [one_mul]`."
      rw [one_mul]
      Hint (hidden := true) "Go on with `Z_sq`. Type `rw [Z_sq]`."
      rw [Z_sq]
    rw [X_sq, one_mul, Z_sq]
    Hint (hidden := true) "The second equation, with `Z` in the middle. Type `rw [mul_assoc, ← mul_assoc Z]`."
    Branch
      rw [mul_assoc]
      Hint (hidden := true) "Go on with `← mul_assoc Z`. Type `rw [← mul_assoc Z]`."
      rw [← mul_assoc Z]
    rw [mul_assoc, ← mul_assoc Z]
    Hint (hidden := true) "Simplify `Z * Z`, remove the factor `1`, and simplify `X * X`. Type `rw [Z_sq, one_mul, X_sq]`."
    Branch
      rw [Z_sq]
      Hint (hidden := true) "Go on with `one_mul`. Type `rw [one_mul]`."
      rw [one_mul]
      Hint (hidden := true) "Go on with `X_sq`. Type `rw [X_sq]`."
      rw [X_sq]
    rw [Z_sq, one_mul, X_sq]
  Hint (strict := true) "State the conclusion of `inv_mul` for `X` and `Z` as one claim `h`, with `have`: first `Z * X * (X * Z) = 1`, then `X * Z * (Z * X) = 1`, joined by `∧`."
  Hint (strict := true) (hidden := true) "Type `have h : Z * X * (X * Z) = 1 ∧ X * Z * (Z * X) = 1`."
  have h : Z * X * (X * Z) = 1 ∧ X * Z * (Z * X) = 1
  Hint "The claim is the conclusion of the last level, with `X` for `A` and `Z` for `B`. Apply that theorem."
  Hint (hidden := true) "Type `apply inv_mul`."
  apply inv_mul
  Hint (hidden := true) "`inv_mul` asks that `X` and `Z` each square to one, as one statement with \"and\". Split it."
  constructor
  Hint (hidden := true) "This is the fact `X_sq` from Pauli World."
  exact X_sq
  Hint (hidden := true) "This is the fact `Z_sq` from Pauli World."
  exact Z_sq
  Hint (hidden := true) "The goal is back, and the claim `h` is among your assumptions. Take it apart into `h1` and `h2`."
  cases h with h1 h2
  Hint "Both equations are among your assumptions. Propose the operator: `use Z * X`. Lean finds the two proofs itself."
  use Z * X

end

end QI

Conclusion "You have made a definition and proved that it is a good one. When the two proofs are among your assumptions, Lean finds them itself; otherwise it asks for them one after the other, as you will see in later worlds. The object is now in your inventory as `invXZ`, with the parts `invXZ.inv`, `invXZ.left` and `invXZ.right`."

NewTactic use
NewDefinition QI.Inverse
NewTheorem QI.inv_mul

open QI
