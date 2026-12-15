import Game.Levels.Circuit.L05_Superposition

World "Circuit"
Level 5
Title "Preparing the Bell state"

Introduction "
Start from $|00\\rangle$, apply a Hadamard to the first qubit, then a controlled-NOT. The result
is the Bell state of Two-Qubit World, `Phi_def : Phi = c • (ket0 ⊗ᵥ ket0 + ket1 ⊗ᵥ ket1)`.

The tensor product of states is linear in its first factor,

`add_kprod : (u + u') ⊗ᵥ v = u ⊗ᵥ v + u' ⊗ᵥ v` and `smul_kprod : (z • u) ⊗ᵥ v = z • (u ⊗ᵥ v)`,

and operators are linear (`mulVec_smul`, `mulVec_add` from Two-Qubit World). After that the
gate meets `ket0 ⊗ᵥ ket0` and `ket1 ⊗ᵥ ket0`, where level 1 tells you what it does.
"

namespace QI

/-- A Hadamard on the first qubit followed by a controlled-NOT turns $|00\rangle$ into the Bell state. -/
Statement bell_prep : CNOT *ᵥ ((H ⊗ 1) *ᵥ (ket0 ⊗ᵥ ket0)) = Phi := by
  Branch
    rw [Phi_def]
    Hint "You unfolded `Phi` first. Now compute the left side: let `H ⊗ 1` act on the product state factor by factor, and use the last level for `H` on `ket0`."
    Hint (hidden := true) "Type `rw [kron_mulVec, H_ket0, one_mulVec]`."
    Branch
      rw [kron_mulVec]
      Hint (hidden := true) "Go on with `H_ket0`. Type `rw [H_ket0]`."
      rw [H_ket0]
      Hint (hidden := true) "Go on with `one_mulVec`. Type `rw [one_mulVec]`."
      rw [one_mulVec]
    rw [kron_mulVec, H_ket0, one_mulVec]
    Hint (hidden := true) "Take the number and the sum out of the tensor product. Type `rw [smul_kprod, add_kprod]`."
    Branch
      rw [smul_kprod]
      Hint (hidden := true) "Go on with `add_kprod`. Type `rw [add_kprod]`."
      rw [add_kprod]
    rw [smul_kprod, add_kprod]
    Hint (hidden := true) "Take the number and the sum out of the action of the gate. Type `rw [mulVec_smul, mulVec_add]`."
    Branch
      rw [mulVec_smul]
      Hint (hidden := true) "Go on with `mulVec_add`. Type `rw [mulVec_add]`."
      rw [mulVec_add]
    rw [mulVec_smul, mulVec_add]
    Hint (hidden := true) "Now use the two levels on the gate, and `X_ket0`. Type `rw [CNOT_ket0, CNOT_ket1, X_ket0]`."
    Branch
      rw [CNOT_ket0]
      Hint (hidden := true) "Go on with `CNOT_ket1`. Type `rw [CNOT_ket1]`."
      rw [CNOT_ket1]
      Hint (hidden := true) "Go on with `X_ket0`. Type `rw [X_ket0]`."
      rw [X_ket0]
    rw [CNOT_ket0, CNOT_ket1, X_ket0]
  Hint "First the Hadamard: let `H ⊗ 1` act factor by factor, and use the last level."
  Hint (hidden := true) "Type `rw [kron_mulVec, H_ket0, one_mulVec]`."
  Branch
    rw [kron_mulVec]
    Hint "The next rule is `H_ket0`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [H_ket0]`."
    rw [H_ket0]
    Hint "The next rule is `one_mulVec`, the last of this step."
    Hint (hidden := true) "Type `rw [one_mulVec]`."
    rw [one_mulVec]
  rw [kron_mulVec, H_ket0, one_mulVec]
  Hint "Take the number and the sum out of the tensor product."
  Hint (hidden := true) "Type `rw [smul_kprod, add_kprod]`."
  Branch
    rw [smul_kprod]
    Hint "The next rule is `add_kprod`, the last of this step."
    Hint (hidden := true) "Type `rw [add_kprod]`."
    rw [add_kprod]
  rw [smul_kprod, add_kprod]
  Hint (hidden := true) "Take the number and the sum out of the action of the gate."
  rw [mulVec_smul, mulVec_add]
  Hint "Now use the two levels on the gate, and `X_ket0`."
  Hint (hidden := true) "Type `rw [CNOT_ket0, CNOT_ket1, X_ket0]`."
  Branch
    rw [CNOT_ket0]
    Hint "The next rule is `CNOT_ket1`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [CNOT_ket1]`."
    rw [CNOT_ket1]
    Hint "The next rule is `X_ket0`, the last of this step."
    Hint (hidden := true) "Type `rw [X_ket0]`."
    rw [X_ket0]
  rw [CNOT_ket0, CNOT_ket1, X_ket0]
  Hint (hidden := true) "The left side is the Bell superposition. Unfold `Phi` on the right."
  rw [Phi_def]

end QI

Conclusion "Two gates turn a product state into a maximally entangled one. The Hadamard creates the superposition, and the controlled-NOT, with the target in $|0\\rangle$, sends each basis term $|a, 0\\rangle$ to $|a, a\\rangle$."

NewTheorem QI.add_kprod QI.kprod_add QI.smul_kprod QI.kprod_smul QI.H_ket0

open QI
