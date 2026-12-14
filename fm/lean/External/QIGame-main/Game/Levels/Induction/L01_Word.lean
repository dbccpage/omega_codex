import Game.Levels.TwoQubit

World "Induction"
Level 1
Title "A product along two sites"

Introduction "
From here on the levels speak of a chain of sites. Three expressions describe it, and you
will see them above the goal:

`s : Fin d` says that `s` is one of the $d$ values $0, \\ldots, d - 1$ of the physical index.

`A : Fin d → Mat D` says that `A` gives a $D \\times D$ matrix `A s` for each such value `s`.

`w : List (Fin d)` says that `w` is a list of such values: one value for each site.

A list of indices is written `[s, t, u]`. The list with `s` in front of the list `w` is
written `s :: w`, and `[s, t]` is `s :: t :: []`.

The ordered product `wprod A w` multiplies the matrices `A s` along the list `w`. It is
defined by two rules:

`wprod_nil : wprod A [] = 1`

`wprod_cons : wprod A (s :: w) = A s * wprod A w`
"

namespace QI

/-- Along two sites the ordered product is the product of the two matrices. -/
Statement {d D : Nat} (A : Fin d → Mat D) (s t : Fin d) : wprod A [s, t] = A s * A t := by
  Hint "Peel off the first site with `wprod_cons`."
  Hint (hidden := true) "Type `rw [wprod_cons]`."
  rw [wprod_cons]
  Hint "Peel off the second site in the same way, then use `wprod_nil`."
  Hint (hidden := true) "Type `rw [wprod_cons, wprod_nil]`."
  Branch
    rw [wprod_cons]
    Hint "The next rule is `wprod_nil`, the last of this step."
    Hint (hidden := true) "Type `rw [wprod_nil]`."
    rw [wprod_nil]
  rw [wprod_cons, wprod_nil]
  Hint "A factor `1` remains at the end. Removing it is routine: use the tool of Two-Qubit World."
  tidy

end QI

Conclusion "The ordered product of a list is the product of its matrices, read from left to right."

NewDefinition QI.wprod
NewTheorem QI.wprod_nil QI.wprod_cons

open QI
