import Game.Levels.Measurement.L09_BellNorm

World "Measurement"
Level 10
Title "Correlations of the Bell state"

Introduction "
The closing level of this world. Measure $X$ on the first qubit of a Bell pair; the
expectation value is $\\langle\\Phi|X \\otimes 1|\\Phi\\rangle$. Measure $X$ on both and multiply the
outcomes; the expectation value is $\\langle\\Phi|X \\otimes X|\\Phi\\rangle$.

The first needs no computation of overlaps. $Z \\otimes Z$ is Hermitian, it fixes the Bell state,
and it anticommutes with $X \\otimes 1$. That is the situation of level 8. You need that $Z$ is
Hermitian, `Z_adjoint : Zᴴ = Z`.

The second follows from results you already have.
"

namespace QI

/-- In the Bell state $X$ on one qubit has expectation zero and $X \otimes X$ has expectation one. -/
Statement bell_correlation :
    ⟪Phi, (X ⊗ 1) *ᵥ Phi⟫ = 0 ∧ ⟪Phi, (X ⊗ X) *ᵥ Phi⟫ = 1 := by
  constructor
  Hint (strict := true) (hidden := true) "For the first, the check is `Z ⊗ Z`. State that it is Hermitian as an intermediate fact, with `have`, under the name `hS`."
  have hS : (Z ⊗ Z)ᴴ = Z ⊗ Z
  Hint (hidden := true) "The adjoint of a tensor product is taken factor by factor with `adjoint_kron`, and `Z` is Hermitian by `Z_adjoint`."
  rw [adjoint_kron, Z_adjoint]
  Hint (hidden := true) "Now use `error_orth` of level 8 with this check: give it `{hS}`, as level 8 gave `hS` to `eigen_orth`."
  apply error_orth hS
  rw [kron_mul, kron_mul, X_mul_Z, neg_kron]
  tidy
  rw [Phi_def, mulVec_smul, mulVec_add, kron_mulVec, kron_mulVec]
  Hint (hidden := true) "`Z` fixes `ket0`, and gives a sign on `ket1` in both factors of the second term. Move both signs out of the tensor product."
  rw [Z_ket0, Z_ket1, neg_kprod, kprod_neg]
  tidy
  Hint (hidden := true) "The second statement: `X ⊗ X` fixes the Bell state by Two-Qubit World, and the Bell state is normalised by level 9."
  rw [XX_Phi, Phi_norm]

end QI

Conclusion "
The outcomes of $X$ are $+1$ and $-1$. Expectation zero on one qubit means that the two are
equally likely. Expectation one for the product means that the two qubits always give the
same outcome. So measuring `X` on both qubits of a Bell pair gives `++` or `--`, each with
probability one half: each local result is equally likely, and either result determines
the other.

The same holds for $Z$, by the same argument with the two checks exchanged: $X \\otimes X$ is
Hermitian, fixes the Bell state and anticommutes with $Z \\otimes 1$, and you showed in this
level that $Z \\otimes Z$ fixes the Bell state. That a single qubit of the pair gives equally
likely outcomes in every basis is a statement about its reduced state, which is half the
identity; Quantum Channel World knows how to form a reduced state.
"

NewTheorem QI.Z_adjoint QI.Phi_norm

open QI
