import Game.Levels.Measurement.L06_Born

World "Measurement"
Level 7
Title "Different eigenvalues, orthogonal states"

Introduction "
Let $S$ be Hermitian, with $\\psi$ an eigenvector for $+1$ and $\\varphi$ an eigenvector for $-1$. Move
$S$ from one slot to the other: $\\langle\\psi|S|\\varphi\\rangle$ is $-\\langle\\psi|\\varphi\\rangle$ if $S$ acts on $\\varphi$, and
$\\langle\\psi|\\varphi\\rangle$ if it acts on $\\psi$. So the overlap equals its own negative.

Two facts are handed to you. A sign in the right slot comes out,

`inner_neg_right : ⟪u, -v⟫ = -⟪u, v⟫`,

and a number that equals its own negative is zero,

`eq_zero_of_neg_eq : -x = x → x = 0`.

The second holds because $2$ can be divided out: $x + x = 0$ gives $2x = 0$, and
multiplying by $c^2$ gives $x = 0$, since $2c^2 = 1$.
"

namespace QI

/-- Eigenvectors of a Hermitian operator for the eigenvalues $+1$ and $-1$ are orthogonal. -/
Statement eigen_orth {n : Nat} {S : Mat n} {ψ φ : Vec n} (hS : Sᴴ = S) (hψ : S *ᵥ ψ = ψ)
    (hφ : S *ᵥ φ = -φ) : ⟪ψ, φ⟫ = 0 := by
  Hint "It is enough to show that the overlap equals its own negative, `-⟪ψ, φ⟫ = ⟪ψ, φ⟫`. That is what `eq_zero_of_neg_eq` asks for."
  Hint (hidden := true) "Type `apply eq_zero_of_neg_eq`."
  apply eq_zero_of_neg_eq
  Hint "Bring the sign into the right slot with `← inner_neg_right`, recognise the `-φ` that appears there as `S *ᵥ φ` with `← hφ`, and move `S` to the left slot."
  Hint (hidden := true) "Type `rw [← inner_neg_right, ← hφ, inner_mulVec]`."
  Branch
    rw [← inner_neg_right]
    Hint "The next rule is `← hφ`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [← hφ]`."
    rw [← hφ]
    Hint "The next rule is `inner_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_mulVec]`."
    rw [inner_mulVec]
  rw [← inner_neg_right, ← hφ, inner_mulVec]
  rw [hS, hψ]

end QI

Conclusion "Normalised orthogonal states can be told apart with certainty by a measurement. Here: a system prepared in an eigenstate of $S$ for $+1$ never gives the outcome $-1$, and the other way round."

NewTheorem QI.eq_zero_of_neg_eq QI.inner_neg_right QI.born_half

open QI
