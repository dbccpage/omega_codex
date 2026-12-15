import Game.Levels.Probability.L03_Different

World "Probability"
Level 4
Title "A detected error changes the state"

Introduction "
In Measurement World you proved that an error $F$ which anticommutes with a Hermitian check
$S$ sends a vector fixed by $S$ to a vector orthogonal to it,

`error_orth : Sᴴ = S → S * F = -(F * S) → S *ᵥ ψ = ψ → ⟪ψ, F *ᵥ ψ⟫ = 0`.

For a normalised $\\psi$ it follows that the error has changed the vector: $F\\psi$ is not $\\psi$.
Because the two are orthogonal, they also do not differ by a phase only.
"

namespace QI

/-- An error that anticommutes with a Hermitian check changes every normalised vector that the check fixes. -/
Statement error_changes {n : Nat} {S F : Mat n} {ψ : Vec n} (hS : Sᴴ = S)
    (hSF : S * F = -(F * S)) (hψ : S *ᵥ ψ = ψ) (hn : ⟪ψ, ψ⟫ = 1) : F *ᵥ ψ ≠ ψ := by
  intro h
  Hint (strict := true) (hidden := true) "State what `error_orth` gives for this error, `⟪ψ, F *ᵥ ψ⟫ = 0`, as a fact `h1`."
  Hint (strict := true) (hidden := true) "Type `have h1 : ⟪ψ, F *ᵥ ψ⟫ = 0`."
  have h1 : ⟪ψ, F *ᵥ ψ⟫ = 0
  Hint "Use `error_orth`, and tell it which check is meant, as in Measurement World: `apply error_orth hS`. Its other two premises are left as goals."
  apply error_orth hS
  exact hSF
  exact hψ
  rw [h, hn] at h1
  Hint (hidden := true) "`{h1}` says `1 = 0`, as in the last level: apply `one_ne_zero`."
  Hint (hidden := true) "Type `apply one_ne_zero`."
  apply one_ne_zero
  exact h1

end QI

Conclusion "The normalisation served only to exclude the zero vector. For the zero vector the statement is false: every operator sends it to itself."

NewTheorem QI.ket0_ne_ket1

open QI
