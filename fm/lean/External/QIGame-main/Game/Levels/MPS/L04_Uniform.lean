import Game.Levels.MPS.L03_GaugeAmp

World "MPS"
Level 4
Title "A chain of equal sites"

Introduction "
`List.replicate n s` is the configuration in which the index `s` is repeated `n` times:

`List.replicate_zero : List.replicate 0 s = []`

`List.replicate_succ : List.replicate (n + 1) s = s :: List.replicate n s`

Suppose the matrix $A_s$ is equal to its own square, as a projector is (it need not be
Hermitian here). Then the ordered
product along a chain of $n + 1$ sites that all carry $s$ is $A_s$ again, however long the
chain. The assumption is `h`; the proof is by induction on `n`.
"

namespace QI

/-- If $A_s$ equals its own square, the ordered product along $n + 1$ sites $s$ is $A_s$. -/
Statement wprod_idem {d D : Nat} (A : Fin d → Mat D) (s : Fin d) (h : A s * A s = A s) (n : Nat) :
    wprod A (List.replicate (n + 1) s) = A s := by
  Hint (hidden := true) "Induction on `n`: first a chain of one site, then one site more."
  Hint (hidden := true) "Type `induction n with n ih`."
  induction n with n ih
  Hint "One site. Unfold the list with `List.replicate_succ` and `List.replicate_zero`, then the ordered product with its two rules."
  Hint (hidden := true) "Type `rw [List.replicate_succ, List.replicate_zero, wprod_cons, wprod_nil]`."
  Branch
    rw [List.replicate_succ]
    Hint "The next rule is `List.replicate_zero`; three rules of this step are left."
    Hint (hidden := true) "Type `rw [List.replicate_zero]`."
    rw [List.replicate_zero]
    Hint "The next rule is `wprod_cons`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [wprod_cons]`."
    rw [wprod_cons]
    Hint "The next rule is `wprod_nil`, the last of this step."
    Hint (hidden := true) "Type `rw [wprod_nil]`."
    rw [wprod_nil]
  rw [List.replicate_succ, List.replicate_zero, wprod_cons, wprod_nil]
  tidy
  Hint "One more site. Peel it off the list and off the ordered product, then use `ih`."
  rw [List.replicate_succ, wprod_cons, ih]
  exact h

end QI

Conclusion "You proved this for any tensor with such a matrix. The next level uses it for the GHZ state."

NewDefinition List.replicate
NewTheorem List.replicate_zero List.replicate_succ QI.gauge_amp

open QI
