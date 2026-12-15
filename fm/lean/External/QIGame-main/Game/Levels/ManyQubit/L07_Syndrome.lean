import Game.Levels.ManyQubit.L05_PhaseFlip

World "ManyQubit"
Level 6
Title "The syndrome on a chain"

Introduction "
The two halves of level 5 are in your list as `Z_site_zeros`, which has no condition, and
`Z_site_ones`.

Stabilizer Code World, in level 6, found both check signs after a flip of the first of
three qubits. Here you prove, for a chain, the sign of the check on qubits $i$ and $i + 1$
after a flip of qubit $i$. The tool is again the principle of error detection from Logic
World:

`syndrome : ∀ S F, S * F = -(F * S) → ∀ ψ, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = -(F *ᵥ ψ)`.

Use it for the check `S = site n i Z * site n (i + 1) Z` and the error `F = site n i X`.

The state `ψ` has the type `Vec (cdim 2 n)`. Here `cdim 2 n` is the dimension of the
register: $n + 1$ systems of dimension $2$, that is $2^{n+1}$.

When you apply it, two goals remain, in this order: that the check and the error
anticommute, and that the check fixes $\\psi$. Type `ψ` as `\\psi`, or click it in the
Symbols tab of the inventory.
"

namespace QI

/-- A bit flip on qubit $i$ changes the outcome of the check on qubits $i$ and $i + 1$. -/
Statement syndrome_n {n i : Nat} (h : i + 1 ≤ n) (ψ : Vec (cdim 2 n))
    (hψ : (site n i Z * site n (i + 1) Z) *ᵥ ψ = ψ) :
    (site n i Z * site n (i + 1) Z) *ᵥ (site n i X *ᵥ ψ) = -(site n i X *ᵥ ψ) := by
  Hint "This is the situation of `syndrome`, which Stabilizer Code World applied to three qubits. Apply it."
  Hint (hidden := true) "Type `apply syndrome`."
  apply syndrome
  Hint "The first goal says that the check and the error anticommute. Level 4 proved it under a condition, so apply `check_anti`; the condition is asked for next."
  Hint (hidden := true) "Type `apply check_anti`."
  apply check_anti
  exact h
  exact hψ

end QI

Conclusion "
On a chain of at least two qubits, a bit flip on any qubit is detected by a neighbouring
check: by the check to its right, as you proved, or, for the last qubit, by the check to
its left. A chain of one qubit has no checks. On two qubits both single flips give the same sign; from three qubits on, the pattern of signs says which qubit was flipped. A phase flip is not detected by any of
these checks, on a chain of any length.
"

NewDefinition QI.cdim
NewTheorem QI.Z_site_zeros QI.Z_site_ones

open QI
