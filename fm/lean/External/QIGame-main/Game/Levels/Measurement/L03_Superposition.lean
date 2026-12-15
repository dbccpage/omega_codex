import Game.Levels.Measurement.L02_Unitary

World "Measurement"
Level 3
Title "A normalised superposition"

Introduction "
The inner product is linear in the right slot,

`inner_add_right : ⟪u, v + w⟫ = ⟪u, v⟫ + ⟪u, w⟫` and `inner_smul_right : ⟪u, a • v⟫ = a * ⟪u, v⟫`,

and in the left slot a number comes out as its complex conjugate:

`inner_add_left : ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫` and `inner_smul_left : ⟪a • u, v⟫ = conj a * ⟪u, v⟫`.

Take two states $u$ and $v$ that are normalised and orthogonal to each other, and form
their equal superposition $c(u + v)$, with $c = 1/\\sqrt{2}$ from Pauli World. It is normalised
again. The four facts about $u$ and $v$ are the assumptions `hu`, `hv`, `huv`, `hvu`.

The number $c$ is real: `conj_c : conj c = c`. You also need `two_mul : 2 * a = a + a` and,
from Pauli World, `c_norm : c * c * 2 = 1`.
"

namespace QI

/-- An equal superposition of two normalised, mutually orthogonal states is normalised. -/
Statement super_norm {n : Nat} (u v : Vec n) (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (huv : ⟪u, v⟫ = 0) (hvu : ⟪v, u⟫ = 0) : ⟪c • (u + v), c • (u + v)⟫ = 1 := by
  Hint "Pull the two numbers out: the right one with `inner_smul_right`, the left one with `inner_smul_left`, which gives `conj c`; and `conj_c` says that this is `c`."
  Hint (hidden := true) "Type `rw [inner_smul_right, inner_smul_left, conj_c]`."
  Branch
    rw [inner_smul_right]
    Hint "The next rule is `inner_smul_left`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [inner_smul_left]`."
    rw [inner_smul_left]
    Hint "The next rule is `conj_c`, the last of this step."
    Hint (hidden := true) "Type `rw [conj_c]`."
    rw [conj_c]
  rw [inner_smul_right, inner_smul_left, conj_c]
  Hint "The goal is `c * (c * ⟪u + v, u + v⟫) = 1`. Expand the overlap into four: first the sum in the right slot, then the sum in the left slot of each of the two terms."
  Hint (hidden := true) "Type `rw [inner_add_right, inner_add_left, inner_add_left]`."
  Branch
    rw [inner_add_right]
    Hint "The next rule is `inner_add_left`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [inner_add_left]`."
    rw [inner_add_left]
    Hint "The next rule is `inner_add_left`, the last of this step."
    Hint (hidden := true) "Type `rw [inner_add_left]`."
    rw [inner_add_left]
  rw [inner_add_right, inner_add_left, inner_add_left]
  rw [hu, hv, huv, hvu]
  tidy
  Hint "Write `1 + 1` as `2 * 1`: the rule `two_mul`, read from right to left."
  Hint (hidden := true) "Type `rw [← two_mul]`."
  rw [← two_mul]
  tidy
  Hint "What remains is `c * (c * 2) = 1`. Move the bracket so that it reads `c * c * 2`, which is `c_norm`."
  rw [← mul_assoc, c_norm]

end QI

Conclusion "You did this computation once, for any two such states. The world uses it twice: for a qubit in the next level, and for the Bell state in level 9. Both $\\langle u|v\\rangle = 0$ and $\\langle v|u\\rangle = 0$ were assumed: for complex vectors each follows from the other, but the rules of this game do not yet say so."

NewDefinition QI.conj
NewTheorem QI.inner_add_right QI.inner_add_left QI.inner_smul_right QI.inner_smul_left QI.conj_c QI.two_mul QI.add_zero QI.zero_add QI.unitary_inner

open QI
