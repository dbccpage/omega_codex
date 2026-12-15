import Game.Levels.Stabilizer.L02_CodeStates

World "Stabilizer"
Level 3
Title "Superpositions"

Introduction "
The code is meant to store a qubit $a|0\\rangle + b|1\\rangle$ as $a|000\\rangle + b|111\\rangle$. Is that state also
fixed by the checks? It is, and for a reason that has nothing to do with three qubits: the
vectors fixed by an operator $S$ form a subspace.

The rules for linearity are

`mulVec_add : A *ᵥ (u + v) = A *ᵥ u + A *ᵥ v` and `mulVec_smul : A *ᵥ (z • u) = z • (A *ᵥ u)`.

The assumptions are named `hψ` and `hφ`. Type `ψ` as `\\psi` and `φ` as `\\phi`, or click
them in the Symbols tab of the inventory.
"

namespace QI

/-- A superposition of two states fixed by $S$ is fixed by $S$. -/
Statement fixed_add {n : Nat} (S : Mat n) (ψ φ : Vec n) (a b : ℂ) (hψ : S *ᵥ ψ = ψ) (hφ : S *ᵥ φ = φ) :
    S *ᵥ (a • ψ + b • φ) = a • ψ + b • φ := by
  Hint "Let `S` act on each term with `mulVec_add`, and move the two numbers out with `mulVec_smul`."
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [hψ, hφ]

end QI

Conclusion "With $\\psi = |000\\rangle$ and $\\varphi = |111\\rangle$: every state $a|000\\rangle + b|111\\rangle$ is a code state. One qubit of information sits in three qubits. (The game does not prove that these are all the code states. They are: the eight basis states $|abc\\rangle$ are common eigenstates of the two checks, and only these two have the eigenvalues $+1, +1$.)"

open QI
