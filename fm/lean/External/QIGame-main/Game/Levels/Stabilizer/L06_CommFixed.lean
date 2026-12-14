import Game.Levels.Stabilizer.L04_ErrorChecks

World "Stabilizer"
Level 5
Title "Commuting keeps a state fixed"

Introduction "
In Logic World you proved `syndrome`: if $F$ anticommutes with $S$, and $S$ fixes $\\psi$, then
$S$ sends $F\\psi$ to its negative. Here is the companion statement for an $F$ that
commutes with $S$: then $F\\psi$ is still fixed.

The statement begins with \"for all\" and has two premises, so the proof begins with `intro`.
Recall `mulVec_mulVec : A *ᵥ (B *ᵥ ψ) = (A * B) *ᵥ ψ`.
"

namespace QI

/-- If $F$ commutes with $S$ and $S$ fixes $\psi$, then $S$ fixes $F\psi$. -/
Statement comm_fixed {n : Nat} : ∀ S F : Mat n, S * F = F * S →
    ∀ ψ : Vec n, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = F *ᵥ ψ := by
  intro S F h ψ hψ
  rw [mulVec_mulVec, h]
  rw [← mulVec_mulVec, hψ]

end QI

Conclusion "An operator that commutes with every check maps the code space to itself. You will use `comm_fixed` in the next level and its idea at the end of the world."

open QI
