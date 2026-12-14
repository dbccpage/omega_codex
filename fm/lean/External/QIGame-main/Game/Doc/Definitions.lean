import GameApi
import Game.MPS

/--
The Pauli operator `X`, the bit flip. As a matrix it is `!![0, 1; 1, 0]`, but in this game
you only need its relations: `X_sq` and `X_mul_Z`.
-/
DefinitionDoc QI.X as "X" in "Operators"

/--
The Pauli operator `Z`, the phase flip. As a matrix it is `!![1, 0; 0, -1]`.
Its relations are `Z_sq` and `X_mul_Z`.
-/
DefinitionDoc QI.Z as "Z" in "Operators"

/--
The Pauli operator `Y`, defined by `Y = I • (X * Z)`. Unfold it with `rw [Y_def]`.
-/
DefinitionDoc QI.Y as "Y" in "Operators"

/--
The Hadamard operator `H = c • (X + Z)`, where `c` is the number `1/√2`.
Unfold it with `rw [H_def]`.
-/
DefinitionDoc QI.H as "H" in "Operators"

/--
The number `c = 1/√2`. All you need to know about it is `c_norm : c * c * 2 = 1`.
-/
DefinitionDoc QI.c as "c" in "Operators"

/-- The basis state `|0⟩` of a qubit. -/
DefinitionDoc QI.ket0 as "ket0" in "States"

/-- The basis state `|1⟩` of a qubit. -/
DefinitionDoc QI.ket1 as "ket1" in "States"

/-- The tensor product `u ⊗ᵥ v` of two single-qubit states. -/
DefinitionDoc QI.kprod as "⊗ᵥ" in "States"

/-- The Bell state `(|00⟩ + |11⟩)/√2`. Unfold it with `rw [Phi_def]`. -/
DefinitionDoc QI.Phi as "Phi" in "States"

/--
The tensor product `A ⊗ B` of two operators: `A` acts on the first qubit and `B` on the
second. Its entries are `(A ⊗ B) (i, j) (k, l) = A i k * B j l`, but in this game you work
with its rules, beginning with `kron_mul`.
-/
DefinitionDoc QI.kron as "⊗" in "Operators"

/-- The word product: `wprod A [s₁, …, sₙ] = A s₁ * ⋯ * A sₙ`, the product of the matrices of the tensor `A` along a configuration. -/
DefinitionDoc QI.wprod as "wprod" in "MPS"

/-- The amplitude `amp A w = trace (wprod A w)` of the configuration `w` in the matrix product state of `A` on a ring. -/
DefinitionDoc QI.amp as "amp" in "MPS"

/-- The weight `prob A w = amp A w * conj (amp A w)` of a configuration. -/
DefinitionDoc QI.prob as "prob" in "MPS"

/-- The double layer `dbl A w = wprod A w ⊗ conj (wprod A w)`. -/
DefinitionDoc QI.dbl as "dbl" in "MPS"

/-- The transfer matrix `E A = ∑ s, A s ⊗ conj (A s)`, a `D² × D²` matrix. -/
DefinitionDoc QI.E as "E" in "MPS"

/-- The GHZ tensor, with bond dimension two: `ghz 0 = P0` and `ghz 1 = P1`. -/
DefinitionDoc QI.ghz as "ghz" in "MPS"

/-- The projector `|0⟩⟨0|`. -/
DefinitionDoc QI.P0 as "P0" in "Operators"

/-- The projector `|1⟩⟨1|`. -/
DefinitionDoc QI.P1 as "P1" in "Operators"

/-- Complex conjugation, of a number or of a matrix entry by entry, without transposing. -/
DefinitionDoc QI.conj as "conj" in "Operators"

/-- `∑ s, f s` is the sum of `f s` over all values of the index `s`. Type `∑` as `\\sum`. -/
DefinitionDoc QI.finSum as "∑" in "MPS"

/-- `wsum n f` is the sum of `f w` over all configurations `w` of a chain of `n` sites. -/
DefinitionDoc QI.wsum as "wsum" in "MPS"

/-- `List.replicate n s` is the list in which `s` is repeated `n` times. -/
DefinitionDoc List.replicate as "List.replicate" in "MPS"

/-- `A *ᵥ ψ` is the operator `A` applied to the state `ψ`. Type `*ᵥ` as `*\\_v`. -/
DefinitionDoc QI.mulVec as "*ᵥ" in "States"

/--
`Inverse A` is the type of inverses of `A`: an operator `inv` together with proofs of
`inv * A = 1` and `A * inv = 1`. To give one, propose the operator with `use`.
-/
DefinitionDoc QI.Inverse as "Inverse" in "Operators"

/--
The inverse of `X * Z` that you defined. Its parts are `invXZ.inv`, `invXZ.left` and
`invXZ.right`.
-/
DefinitionDoc QI.invXZ as "invXZ" in "Operators"

/-- `trace A` is the trace of the matrix `A`. -/
DefinitionDoc QI.trace as "trace" in "Operators"

/-- `Aᴴ` is the adjoint (conjugate transpose) of `A`. Type `ᴴ` as `\\^H`. -/
DefinitionDoc QI.adjoint as "ᴴ" in "Operators"

/--
The controlled-NOT gate, `CNOT = P0 ⊗ 1 + P1 ⊗ X`. The first qubit is the control: when it
is `|0⟩` nothing happens, when it is `|1⟩` the second qubit is flipped.
-/
DefinitionDoc QI.CNOT as "CNOT" in "Operators"

/--
The inverse of the circuit `CNOT * (H ⊗ 1)` that you defined. Its parts are `bellInv.inv`,
`bellInv.left` and `bellInv.right`.
-/
DefinitionDoc QI.bellInv as "bellInv" in "Operators"

/--
The inverse of `tpow X n`, the flip of every qubit, that you defined. Its parts are
`flipInv.inv`, `flipInv.left` and `flipInv.right`.
-/
DefinitionDoc QI.flipInv as "flipInv" in "Operators"

/--
`tr₂ A` is the partial trace of `A` over the second factor of a tensor product:
`tr₂ (A ⊗ B) = trace B • A`. Type `tr₂` as `tr\\_2`.
-/
DefinitionDoc QI.ptrace as "tr₂" in "Operators"

/--
Dephasing of a qubit, `dephase ρ = P0 * ρ * P0 + P1 * ρ * P1`: the diagonal part of `ρ`
in the basis `|0⟩`, `|1⟩`.
-/
DefinitionDoc QI.dephase as "dephase" in "Operators"

/--
`tpow A n` is the operator `A` on each of `n + 1` sites, `A ⊗ A ⊗ ⋯ ⊗ A`. The register is
never empty: `n` counts the sites after the first.
-/
DefinitionDoc QI.tpow as "tpow" in "Registers"

/-- `kpow v n` is the product state with `v` on each of `n + 1` sites. -/
DefinitionDoc QI.kpow as "kpow" in "Registers"

/-- `ghzState n` is the GHZ state `(|00…0⟩ + |11…1⟩)/√2` of `n + 1` qubits. -/
DefinitionDoc QI.ghzState as "ghzState" in "Registers"

/--
`site n i A` is the operator `A` on qubit `i` of a register of `n + 1` qubits, numbered
`0, …, n` from the left, and the identity on every other qubit. For `i > n` there is no such
qubit and the value is the identity, a junk value.
-/
DefinitionDoc QI.site as "site" in "Registers"

/--
`cdim k n` is the dimension of a register of `n + 1` systems of dimension `k` each. For
qubits, `cdim 2 n` is `2 ^ (n + 1)`.
-/
DefinitionDoc QI.cdim as "cdim" in "Registers"

/--
`⟪u, v⟫` is the inner product of two vectors, the number `⟨u|v⟩`. It is linear in `v`, and a
number in front of `u` comes out as its complex conjugate. The brackets are in the Symbols
tab; they can also be typed as `\\<<` and `\\>>`.
-/
DefinitionDoc QI.inner as "⟪ , ⟫" in "States"

/-- `ketp` is the state `|+⟩ = (|0⟩ + |1⟩)/√2`, that is `c • (ket0 + ket1)`. -/
DefinitionDoc QI.ketp as "ketp" in "States"

/-- `bket s` is the basis vector of one qubit with the label `s`: `bket 0 = ket0` and `bket 1 = ket1`. -/
DefinitionDoc QI.bket as "bket" in "MPS"

/-- `mpsVec A n B` is the vector of the matrix product state of the matrices `A 0`, `A 1` on `n + 1` qubits with the boundary matrix `B`: the sum over all configurations of `trace (B * A s₀ * ⋯ * A sₙ) • |s₀ … sₙ⟩`. The ring is `B = 1`. -/
DefinitionDoc QI.mpsVec as "mpsVec" in "MPS"
