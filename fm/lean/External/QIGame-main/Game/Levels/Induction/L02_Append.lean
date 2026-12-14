import Game.Levels.Induction.L01_Word

World "Induction"
Level 2
Title "Joining two chains"

Introduction "
Two lists `u` and `v` are joined by `u ++ v`. Joining is defined by

`List.nil_append : [] ++ v = v`

`List.cons_append : (s :: u) ++ v = s :: (u ++ v)`

A statement about every list is proved by induction: first for the empty list, then for
`s :: u` assuming it for `u`.

The tactic `induction u with s u ih` splits the goal into these two cases. In the second
case the assumption for `u` is called `ih`, and you use it with `rw [ih]`.
"

namespace QI

/-- The ordered product of a joined chain is the product of the two ordered products. -/
Statement wprod_append {d D : Nat} (A : Fin d → Mat D) (u v : List (Fin d)) :
    wprod A (u ++ v) = wprod A u * wprod A v := by
  Hint "Start the induction on `u`: `induction u with s u ih`."
  induction u with s u ih
  Hint "The empty chain. Simplify `[] ++ v` with `List.nil_append`, then use `wprod_nil`."
  Hint (hidden := true) "Type `rw [List.nil_append, wprod_nil]`."
  Branch
    rw [List.nil_append]
    Hint "The next rule is `wprod_nil`, the last of this step."
    Hint (hidden := true) "Type `rw [wprod_nil]`."
    rw [wprod_nil]
  rw [List.nil_append, wprod_nil]
  tidy
  Hint "The chain `s :: u`. Move `s` outside the join with `List.cons_append`, so that the left side reads `s :: (u ++ v)`; then peel off `s` on both sides with `wprod_cons`."
  Hint (hidden := true) "Type `rw [List.cons_append, wprod_cons, wprod_cons]`."
  Branch
    rw [List.cons_append]
    Hint "The next rule is `wprod_cons`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [wprod_cons]`."
    rw [wprod_cons]
    Hint "The next rule is `wprod_cons`, the last of this step."
    Hint (hidden := true) "Type `rw [wprod_cons]`."
    rw [wprod_cons]
  rw [List.cons_append, wprod_cons, wprod_cons]
  rw [ih]
  rw [mul_assoc]

end QI

Conclusion "This is the first statement of the game that holds for chains of every length."

NewTactic induction
NewTheorem List.nil_append List.cons_append

open QI
