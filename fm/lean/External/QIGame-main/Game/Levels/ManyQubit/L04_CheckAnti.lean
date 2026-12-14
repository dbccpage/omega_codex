import Game.Levels.ManyQubit.L03_SameSite

World "ManyQubit"
Level 4
Title "An error meets a check"

Introduction "
In Stabilizer Code World the check $Z \\otimes Z \\otimes 1$ anticommuted with a flip of the first qubit
(level 4 there). Now the same on a chain.

The repetition code has one check for each pair of neighbours: `site n i Z * site n (i + 1) Z`
compares qubits $i$ and $i + 1$. Suppose qubit $i$ is flipped. The error `site n i X` meets
the check on one qubit, where one has $X$ and the other $Z$, so they should anticommute.

The condition `h : i + 1 ≤ n` says that both qubits of the check are in the register. The
proof needs two facts about numbers that follow from it: `i + 1 ≠ i` and `i ≤ n`. The new
tactic `omega` proves statements about natural numbers that are built from `+`, `=`, `≠`,
`≤` and `<`, using the assumptions it finds. State each fact with `have`, as in Pauli
World: `have h1 : …` makes the fact the goal, and once it is proved you are back at the
old goal with `h1` among the assumptions.

Type `≠` as `\\ne` and `≤` as `\\le`.
"

namespace QI

/-- A bit flip on qubit $i$ anticommutes with the check on qubits $i$ and $i + 1$. -/
Statement check_anti {n i : Nat} (h : i + 1 ≤ n) :
    site n i Z * site n (i + 1) Z * site n i X = -(site n i X * (site n i Z * site n (i + 1) Z)) := by
  Hint (strict := true) (hidden := true) "The two qubits of the check are different. State this as a fact: `have h1 : i + 1 ≠ i`."
  Hint (strict := true) (hidden := true) "Type `have h1 : i + 1 ≠ i`."
  have h1 : i + 1 ≠ i
  Hint "The goal is now this statement about numbers. `omega` proves it."
  omega
  Hint (strict := true) (hidden := true) "Qubit `i` is in the register, because qubit `i + 1` is. State it under the name `h2`."
  Hint (strict := true) (hidden := true) "Type `have h2 : i ≤ n`."
  have h2 : i ≤ n
  Hint "It follows from `h` by arithmetic."
  omega
  Hint "Bring `X` next to the `Z` on its own qubit: regroup the left side to the right, exchange the operators on the two different qubits with `site_comm {h1}`, and regroup both sides to the left, so that each begins with the two operators on qubit `i`."
  rw [mul_assoc, site_comm h1, ← mul_assoc, ← mul_assoc]
  Hint "The right side contains `site n i X * site n i Z`. Level 3 turns it into minus the product in the other order: use `same_anti {h2}`. Then move the sign out of the product and cancel the two signs."
  Hint (hidden := true) "Type `rw [same_anti {h2}, neg_mul, neg_neg]`."
  Branch
    rw [same_anti h2]
    Hint "The next rule is `neg_mul`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [neg_mul]`."
    rw [neg_mul]
    Hint "The next rule is `neg_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [neg_neg]`."
    rw [neg_neg]
  rw [same_anti h2, neg_mul, neg_neg]

end QI

Conclusion "If $i$ is not the first qubit, the check on qubits $i - 1$ and $i$ anticommutes with the same error too. Every other check commutes with it, because it acts on other qubits."

NewTactic omega
NewTheorem QI.same_anti

open QI
