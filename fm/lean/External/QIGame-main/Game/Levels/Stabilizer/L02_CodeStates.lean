import Game.Levels.Stabilizer.L01_Checks

World "Stabilizer"
Level 2
Title "Two code states"

Introduction "
The states $|000\\rangle$ and $|111\\rangle$ are written `ket0 ⊗ᵥ ket0 ⊗ᵥ ket0` and
`ket1 ⊗ᵥ ket1 ⊗ᵥ ket1`; like `⊗`, the product `⊗ᵥ` is read from the left, `(u ⊗ᵥ v) ⊗ᵥ w`. In both, neighbouring qubits agree, so the checks should leave
them unchanged.

A tensor product of operators acts factor by factor,

`kron_mulVec : (A ⊗ B) *ᵥ (u ⊗ᵥ v) = (A *ᵥ u) ⊗ᵥ (B *ᵥ v)`,

and again you use it twice. The goal is an \"and\" of two statements; `constructor` splits it.
"

namespace QI

/-- The first check fixes $|000\rangle$ and $|111\rangle$. -/
Statement code_states :
    (Z ⊗ Z ⊗ (1 : Op)) *ᵥ (ket0 ⊗ᵥ ket0 ⊗ᵥ ket0) = ket0 ⊗ᵥ ket0 ⊗ᵥ ket0
    ∧ (Z ⊗ Z ⊗ (1 : Op)) *ᵥ (ket1 ⊗ᵥ ket1 ⊗ᵥ ket1) = ket1 ⊗ᵥ ket1 ⊗ᵥ ket1 := by
  constructor
  Hint "First `|000⟩`. Let the operator act factor by factor; there are two tensor products, so the rule is needed twice. Then `Z` leaves `ket0` alone."
  Hint (hidden := true) "Type `rw [kron_mulVec, kron_mulVec, Z_ket0]`."
  Branch
    rw [kron_mulVec]
    Hint "The next rule is `kron_mulVec`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [kron_mulVec]`."
    rw [kron_mulVec]
    Hint "The next rule is `Z_ket0`, the last of this step."
    Hint (hidden := true) "Type `rw [Z_ket0]`."
    rw [Z_ket0]
  rw [kron_mulVec, kron_mulVec, Z_ket0]
  tidy
  Hint "Now `|111⟩`. Begin in the same way. This time `Z_ket1` puts a sign on each of the first two qubits; one rewrite does both, since they are the same expression."
  rw [kron_mulVec, kron_mulVec, Z_ket1]
  Hint "The goal contains `-ket1 ⊗ᵥ -ket1`. Move both signs out of that tensor product, first the left one with `neg_kprod` and then the right one with `kprod_neg`. In the other order `neg_kprod` would act on the outer tensor product, and the two signs would not end up next to each other."
  Hint (hidden := true) "Type `rw [neg_kprod, kprod_neg]`."
  Branch
    rw [neg_kprod]
    Hint "The next rule is `kprod_neg`, the last of this step."
    Hint (hidden := true) "Type `rw [kprod_neg]`."
    rw [kprod_neg]
  rw [neg_kprod, kprod_neg]
  tidy

end QI

Conclusion "The second check, $1 \\otimes Z \\otimes Z$, with its two $Z$ on qubits 2 and 3, fixes both states for the same reason. So $|000\\rangle$ and $|111\\rangle$ lie in the code space."

open QI
