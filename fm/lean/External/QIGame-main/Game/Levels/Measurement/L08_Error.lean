import Game.Levels.Measurement.L07_Eigen

World "Measurement"
Level 8
Title "A detected error"

Introduction "
Logic World ended with this: if an error $F$ anticommutes with a check $S$ that fixes $\\psi$,
then $S$ changes the sign of the damaged state $F\\psi$,

`syndrome : ∀ S F, S * F = -(F * S) → ∀ ψ, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = -(F *ᵥ ψ)`.

So $\\psi$ and $F\\psi$ satisfy the equations for the eigenvalues $+1$ and $-1$ of $S$, and by
level 7 they are orthogonal, if $S$ is Hermitian.

The theorem of level 7 must be told which operator is meant. Its first argument is the
proof that the operator is Hermitian: `apply eigen_orth hS` uses it for the `S` of `hS`.
"

namespace QI

/-- An error that anticommutes with a Hermitian check makes the state orthogonal to the original. -/
Statement error_orth {n : Nat} {S F : Mat n} {ψ : Vec n} (hS : Sᴴ = S)
    (hSF : S * F = -(F * S)) (hψ : S *ᵥ ψ = ψ) : ⟪ψ, F *ᵥ ψ⟫ = 0 := by
  Hint "Use level 7 for the states `ψ` and `F *ᵥ ψ`, and tell it which operator is meant."
  Hint (hidden := true) "Type `apply eigen_orth hS`."
  apply eigen_orth hS
  exact hψ
  Hint "The second is that `S` changes the sign of `F *ᵥ ψ`. That is the last level of Logic World."
  Hint (hidden := true) "Type `apply syndrome`."
  apply syndrome
  exact hSF
  exact hψ

end QI

Conclusion "
Read in two ways, for a normalised state $\\psi$. First: provided $F\\psi$ is not zero, which
a unitary error guarantees by level 2, the damaged state lies in the eigenspace of the
check $S$ for $-1$, while $\\psi$ lies in the one for $+1$. So measuring $S$ tells the
original state from the damaged one, normalised, with certainty; their orthogonality is
what you proved. Second: a Hermitian observable $F$ that anticommutes with a Hermitian
operator fixing $\\psi$ has expectation value zero in $\\psi$.
"

NewTheorem QI.eigen_orth

open QI
