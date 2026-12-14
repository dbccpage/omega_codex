import Game.Levels.Probability.L04_ErrorChanges

World "Probability"
Level 5
Title "Hermitian operators have real expectation values"

Introduction "
The inner product has a symmetry. Exchanging the two vectors conjugates the number,

`inner_conj_symm : conj ⟪u, v⟫ = ⟪v, u⟫`.

In bra-ket notation this is $\\langle u|v\\rangle^* = \\langle v|u\\rangle$. A number that equals its own conjugate is real.

In a normalised state $\\psi$, the expectation value of an operator $A$ is $\\langle \\psi|A|\\psi\\rangle$. The
proof below works for any vector $\\psi$.
"

namespace QI

/-- For a Hermitian operator $A$, the number $\langle \psi|A|\psi\rangle$ equals its own conjugate: it is real. -/
Statement expect_real {n : Nat} (A : Mat n) (ψ : Vec n) (hA : Aᴴ = A) : conj ⟪ψ, A *ᵥ ψ⟫ = ⟪ψ, A *ᵥ ψ⟫ := by
  Hint "Exchange the two slots with `inner_conj_symm`. Then `A` stands in the left slot. Move it to the right slot with `inner_mulVec_left`, where it appears as `Aᴴ`, and use that `A` is Hermitian."
  Hint (hidden := true) "Type `rw [inner_conj_symm, inner_mulVec_left, hA]`."
  Branch
    rw [inner_conj_symm]
    Hint "The next rule is `inner_mulVec_left`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [inner_mulVec_left]`."
    rw [inner_mulVec_left]
    Hint "The next rule is `hA`, the last of this step."
    Hint (hidden := true) "Type `rw [hA]`."
    rw [hA]
  rw [inner_conj_symm, inner_mulVec_left, hA]

end QI

Conclusion "A Hermitian observable has a real expectation value in every state. In particular the weight $\\langle \\psi|P|\\psi\\rangle$ of a Hermitian projector is real. For a probability that is not enough; the next levels bring the order."

NewDefinition QI.conj
NewTheorem QI.inner_conj_symm QI.error_changes

open QI
